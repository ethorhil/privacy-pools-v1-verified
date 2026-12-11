# M2 (partial, no ptau): zkey section 4 holds the constraint coefficients (Montgomery form), copied from
# the r1cs; it does not depend on the powers of tau. Compare it, and the header counts, between
# two zkeys. usage: python3 -I match-m2-coef-compare.py <zkeyA> <zkeyB>
import struct, sys, hashlib
def secs(f):
    d = open(f, 'rb').read(); n = struct.unpack('<I', d[8:12])[0]; p = 12; s = {}
    for _ in range(n):
        t, l = struct.unpack('<IQ', d[p:p+12]); s[t] = d[p+12:p+12+l]; p += 12 + l
    return s
def hdr(s):
    h = s[2]; nq = struct.unpack('<I', h[:4])[0]; o = 4 + nq; nr = struct.unpack('<I', h[o:o+4])[0]; o += 4 + nr
    return struct.unpack('<III', h[o:o+12])  # nVars, nPublic, domainSize
a, b = secs(sys.argv[1]), secs(sys.argv[2])
print(sys.argv[1]); print(sys.argv[2])
print('header (nVars, nPublic, domainSize):', hdr(a), hdr(b), 'equal:', hdr(a) == hdr(b))
print('section 4 (coefficients): %d bytes sha256 %s vs %d bytes sha256 %s; equal: %s' % (
    len(a[4]), hashlib.sha256(a[4]).hexdigest()[:16], len(b[4]), hashlib.sha256(b[4]).hexdigest()[:16], a[4] == b[4]))
