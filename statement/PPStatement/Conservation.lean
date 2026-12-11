import PPStatement.Statement
import PPStatement.Contract
import PPStatement.TreeAgree

/-!
# Conservation over many steps

Added after the two circuit statements were frozen, as new files only.

In plain words: **over any sequence of deposits, withdrawals and ragequits, the pool pays out no
more than was paid in (`ConservationGlobal`), and every payout can be charged to one deposit so
that no deposit is charged more than its own value, a withdrawal only to a deposit whose label has
a path to the ASP root its proof showed, and a ragequit only to a deposit made by the caller
(`ConservationPerDeposit`).** Both hold for every hash, unless one of the named events of
`Break` happened in the trace; the ragequit attribution also needs that no two deposits of the
trace got the same label (`LabelRepeat`, K8).

The model is the pool of `Contract.lean`, unchanged: a trace is a list of calls
(`PoolStep`), run from `PoolState.initial`, each call one of `PoolState.deposit`,
`PoolState.withdraw`, `PoolState.ragequit` that returned `some` (`Run`). The circuit enters only
through `WithdrawSound` and `CommitmentSound` and through S5a (`TraceAccepted`).

The bookkeeping (`Book`) is computed from the trace alone, not from the pool state: which deposits
were made with which label, the opening the pool or the withdrawal's witness gave for every leaf
(`Entry`), and for every payout the deposit it is charged to (the deposit the spent leaf descends
from).
-/

namespace PPStatement

variable (H : Hashes) {Addr : Type}

/-! ## Traces -/

/-- One call to the pool, with its arguments. A spend step also records the witness the prover
used (`w`): by S5a an accepted proof comes from a satisfying assignment the prover knows, and the
trace names it so that every exception below can name the values involved.
* `deposit`: `PrivacyPool.deposit` as called by the Entrypoint (`PrivacyPool.sol:82-107`).
* `withdraw`: `PrivacyPool.withdraw` (`PrivacyPool.sol:110-129`); `pub` the eight signals,
  `verified` the verifier's answer.
* `ragequit`: `PrivacyPool.ragequit` (`PrivacyPool.sol:132-150`). -/
inductive PoolStep (Addr : Type) where
  | deposit (depositor : Addr) (value precommitment : ℕ)
  | withdraw (pub : Fin 8 → F) (senderIsProcessooor contextOk : Prop) (aspLatest : F)
      (verified : Prop) (w : WithdrawWitness)
  | ragequit (pub : Fin 4 → F) (sender : Addr) (verified : Prop) (w : CommitmentWitness)

/-- Run one call on a state: the new state, the amount paid in and the amount paid out, or `none`
if the call reverts. Paid in is the deposit value; paid out is what `withdraw` and `ragequit`
return. -/
noncomputable def PoolStep.exec (labelOf : ℕ → F) (s : PoolState Addr) :
    PoolStep Addr → Option (PoolState Addr × ℕ × ℕ)
  | .deposit d v p => (PoolState.deposit H labelOf s d v p).map fun r => (r.1, v, 0)
  | .withdraw pub so co asp ver _ =>
      (PoolState.withdraw H s pub so co asp ver).map fun r => (r.1, 0, r.2)
  | .ragequit pub snd ver _ => (PoolState.ragequit s pub snd ver).map fun r => (r.1, 0, r.2)

/-- `Run H labelOf tr s pin pout`: starting from `PoolState.initial`, every call of `tr`
succeeds, the pool ends in `s`, and `pin` was paid in and `pout` paid out in total. `labelOf k`
is the label the pool computes for nonce `k` (K8). -/
inductive Run (labelOf : ℕ → F) : List (PoolStep Addr) → PoolState Addr → ℕ → ℕ → Prop
  | nil : Run labelOf [] PoolState.initial 0 0
  | snoc {tr : List (PoolStep Addr)} {s s' : PoolState Addr} {pin pout i o : ℕ}
      {st : PoolStep Addr} :
      Run labelOf tr s pin pout → PoolStep.exec H labelOf s st = some (s', i, o) →
      Run labelOf (tr ++ [st]) s' (pin + i) (pout + o)

/-- S5a with K1, for one trace: every spend call whose verifier flag is true carries a witness
the circuit accepts for its public signals (read in `ProofLib.sol` order). -/
def TraceAccepted (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
    (CAccepts : CommitmentPublic → CommitmentWitness → Prop) (tr : List (PoolStep Addr)) :
    Prop :=
  ∀ st ∈ tr, match st with
    | .deposit .. => True
    | .withdraw pub _ _ _ ver w => ver → WAccepts (WithdrawPublic.ofSignals pub) w
    | .ragequit pub _ ver w => ver → CAccepts (CommitmentPublic.ofSignals pub) w

/-! ## The book: computed from the trace alone -/

/-- One leaf and the opening recorded for it: for a deposit leaf the pool's own inputs
(`PrivacyPool.sol:98`), for a change leaf the withdrawal witness's change note (W4). `origin` is
the index (from 0) of the deposit the leaf descends from. -/
structure Entry where
  leaf : F
  value : F
  label : F
  pre : F
  origin : ℕ

/-- The deposit a leaf descends from: the origin of its first entry (0 if it has none). The
default is never used in a trace without a `Break`: every spent leaf has an entry (the pool's own
check for a ragequit, W1 with E1 for a withdrawal), and leaves are distinct (K7). -/
def originOf (ledger : List Entry) (c : F) : ℕ :=
  ((ledger.find? (fun e => decide (e.leaf = c))).map Entry.origin).getD 0

/-- The book of a trace prefix. -/
structure Book (Addr : Type) where
  /-- Each deposit: depositor, value, label (`labelOf` of the nonce, K8). -/
  deposits : List (Addr × ℕ × F)
  /-- Each inserted leaf, in insertion order, with its recorded opening. -/
  ledger : List Entry
  /-- Each payout: the deposit it is charged to, and the spend call. -/
  charges : List (ℕ × PoolStep Addr)

/-- The amount a call pays out if it succeeds: `withdrawnValue` or `value`, signal 2 of either
proof (`PrivacyPool.sol:124,147`). -/
def PoolStep.paid : PoolStep Addr → ℕ
  | .deposit .. => 0
  | .withdraw pub .. => (pub 2).val
  | .ragequit pub .. => (pub 2).val

/-- Book one call. -/
def Book.step (labelOf : ℕ → F) (b : Book Addr) : PoolStep Addr → Book Addr
  | .deposit d v p =>
    let l := labelOf (b.deposits.length + 1)
    { b with
      deposits := b.deposits ++ [(d, v, l)],
      ledger := b.ledger ++ [⟨H.h3 (v : F) l (p : F), (v : F), l, (p : F), b.deposits.length⟩] }
  | st@(.withdraw pub _ _ _ _ w) =>
    let o := originOf b.ledger (w.spent H)
    { b with
      ledger := b.ledger ++
        [⟨pub 0, w.existingValue - pub 2, w.label, precommitment H w.newNullifier w.newSecret, o⟩],
      charges := b.charges ++ [(o, st)] }
  | st@(.ragequit pub _ _ _) =>
    { b with charges := b.charges ++ [(originOf b.ledger (pub 0), st)] }

/-- The book of a trace. -/
def book (labelOf : ℕ → F) (tr : List (PoolStep Addr)) : Book Addr :=
  tr.foldl (Book.step H labelOf) ⟨[], [], []⟩

/-- Total charged to deposit `d`. -/
def Book.charged (b : Book Addr) (d : ℕ) : ℕ :=
  ((b.charges.filter (fun c => decide (c.1 = d))).map (fun c => c.2.paid)).sum

/-- The value of deposit `d` (0 if there is none). -/
def Book.depositValue (b : Book Addr) (d : ℕ) : ℕ :=
  ((b.deposits[d]?).map (fun x => x.2.1)).getD 0

/-! ## The named events -/

/-- The leaf a spend call consumes and the opening its witness gives:
(leaf, value, label, nullifier, secret). For a withdrawal the spent commitment of the witness
(W1); for a ragequit the public commitment with the public value and label (C1). -/
def PoolStep.spendOf : PoolStep Addr → Option (F × F × F × F × F)
  | .deposit .. => none
  | .withdraw _ _ _ _ _ w =>
      some (w.spent H, w.existingValue, w.label, w.existingNullifier, w.existingSecret)
  | .ragequit pub _ _ w => some (pub 0, pub 2, pub 3, w.nullifier, w.secret)

/-- The three hash events of `MemberOrBreak` (`Tree.lean`), without its first disjunct. -/
def PathBreak {α : Type} (h : α → α → α) (L : List α) (x : α) (path : List (Step α)) : Prop :=
  (∃ q ∈ imtPairs h L, h q.1 q.2 = x) ∨
  (∃ p ∈ pathPairs h x path, h p.1 p.2 ∈ L) ∨
  (∃ p ∈ pathPairs h x path, ∃ q ∈ imtPairs h L, p ≠ q ∧ h p.1 p.2 = h q.1 q.2)

/-- A named hash event between values of the trace. Each is an exception the theorems allow; none
is a hypothesis on `H` as a whole.
* E1 (S1): a withdrawal's state path reaches a root of a prefix of the pool's leaves, and the
  path shows one of the three events of `MemberOrBreak` against that prefix.
* E2 (S6, `LeafCollides`): a spend opens its leaf with other inputs of the three-input hash than
  the ones recorded for that leaf.
* E3 (S6, `OpeningsCollide`): two spends of one leaf open it differently. -/
def Break (labelOf : ℕ → F) (tr : List (PoolStep Addr)) : Prop :=
  (∃ tr1 tr2 pub so co asp ver w, tr = tr1 ++ PoolStep.withdraw pub so co asp ver w :: tr2 ∧
    ∃ S, S <+: ((book H labelOf tr1).ledger.map Entry.leaf) ∧
      imtRoot H.h2 S = some (pub 3) ∧ PathBreak H.h2 S (w.spent H) w.statePath) ∨
  (∃ tr1 st tr2, tr = tr1 ++ st :: tr2 ∧ ∃ c v l n s, st.spendOf H = some (c, v, l, n, s) ∧
    ∃ e ∈ (book H labelOf tr1).ledger, e.leaf = c ∧
      LeafCollides H v l (precommitment H n s) e.value e.label e.pre) ∨
  (∃ tr1 st1 tr2 st2 tr3, tr = tr1 ++ st1 :: tr2 ++ st2 :: tr3 ∧
    ∃ c v l n s v' l' n' s', st1.spendOf H = some (c, v, l, n, s) ∧
      st2.spendOf H = some (c, v', l', n', s') ∧ OpeningsCollide H v l n s v' l' n' s')

/-- K8 as an event: two deposits of the trace got the same label. -/
def LabelRepeat (labelOf : ℕ → F) (tr : List (PoolStep Addr)) : Prop :=
  ∃ i j, i < j ∧ j < (book H labelOf tr).deposits.length ∧ labelOf (i + 1) = labelOf (j + 1)

/-! ## The two theorems, as propositions -/

/-- **Global conservation.** For every trace that runs, with S5a for its spend calls: the pool
paid out at most what was paid in, or a named event of `Break` happened. -/
def ConservationGlobal (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
    (CAccepts : CommitmentPublic → CommitmentWitness → Prop) : Prop :=
  ∀ (labelOf : ℕ → F) (tr : List (PoolStep Addr)) (s : PoolState Addr) (pin pout : ℕ),
    Run H labelOf tr s pin pout → TraceAccepted WAccepts CAccepts tr →
    pout ≤ pin ∨ Break H labelOf tr

/-- **Per-deposit conservation.** For every trace that runs, with S5a for its spend calls, unless
a named event of `Break` happened:
1. every payout is charged to a deposit of the trace;
2. no deposit is charged more than its value;
3. a withdrawal is charged only to a deposit whose label has a path (the withdrawal witness's
   ASP path) to the ASP root the withdrawal showed, signal 5, and signal 5 is the latest posted
   ASP root the call was given (`asp`, the pool's check K3);
4. a ragequit is charged only to a deposit made by the caller, unless two deposits of the trace
   got the same label. -/
def ConservationPerDeposit (WAccepts : WithdrawPublic → WithdrawWitness → Prop)
    (CAccepts : CommitmentPublic → CommitmentWitness → Prop) : Prop :=
  ∀ (labelOf : ℕ → F) (tr : List (PoolStep Addr)) (s : PoolState Addr) (pin pout : ℕ),
    Run H labelOf tr s pin pout → TraceAccepted WAccepts CAccepts tr →
    Break H labelOf tr ∨
    let b := book H labelOf tr
    (∀ c ∈ b.charges, c.1 < b.deposits.length) ∧
    (∀ d, b.charged d ≤ b.depositValue d) ∧
    (∀ d pub so co asp ver w, (d, PoolStep.withdraw pub so co asp ver w) ∈ b.charges →
      pub 5 = asp ∧ ∃ x ∈ b.deposits[d]?, climb H.h2 x.2.2 w.aspPath = pub 5) ∧
    (LabelRepeat H labelOf tr ∨
      ∀ d pub sender ver w, (d, PoolStep.ragequit pub sender ver w) ∈ b.charges →
        ∃ x ∈ b.deposits[d]?, x.1 = sender)

end PPStatement
