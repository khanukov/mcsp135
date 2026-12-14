"""Exhaustive finite reference model. The oracle is replaced by full voting."""
from itertools import product, combinations_with_replacement

def check(pool, bits):
    v = pool
    log = []
    def vote(i):
        return int(2*sum(f[i] for f in v) >= len(v))
    h = tuple(map(vote, range(len(bits))))
    for i, b in enumerate(bits):
        if h[i] != b:
            log.append((i,b,h))
            w = tuple(f for f in v if f[i] == b)
            assert 2*len(w) <= len(v)
            assert len(log) <= len(pool).bit_length()
            v = w
            if not v:
                assert bits not in pool
                return
            h = tuple(map(vote, range(len(bits))))
        def read(j):
            for end, label, old in log:
                if j <= end:
                    return label if j == end else old[j]
            return h[j]
        decoded = tuple(map(read, range(i+1)))
        assert decoded == bits[:i+1]
    assert (decoded in pool) == (bits in pool)

count = 0
for n in range(1,5):
    tables = list(product(range(2), repeat=n))
    for size in range(1,5):
        for pool in combinations_with_replacement(tables,size):
            for bits in tables:
                check(pool,bits)
                count += 1
print(count, "pool/table pairs passed")

# Tiny linear maps from two bits to one. Compare isolation to rival tuples.
for mask in range(16):
    S = [u for u in range(4) if mask >> u & 1]
    for matrices in product(range(4), repeat=2):
        def apply(m,u):
            return (m & u).bit_count() % 2
        isolated = all(any(sum(apply(m,u)==apply(m,v) for v in S)==1
                           for m in matrices) for u in S)
        bad = any(all(v!=u and apply(m,u)==apply(m,v)
                      for m,v in zip(matrices,vs))
                  for u in S for vs in product(S,repeat=2))
        assert isolated != bad
print("256 isolation tests passed")
