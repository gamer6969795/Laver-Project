#!/usr/bin/env python3
"""Small Laver-table calculator for the q(5) desk.

  python tools/laver.py periods 10      first-row period of A_0 .. A_10
  python tools/laver.py row 5 11        row 11 of A_5
  python tools/laver.py entry 9 1 16    the entry 1*16 of A_9
  python tools/laver.py check           re-check the facts the site quotes

A_n has elements 1 .. 2^n. The value 2^n plays the role of 0.
"""
import sys

def rows(n):
    """One period of every row of A_n; row a is a list, repeat it to read on."""
    N = 1 << n
    r = [None] * (N + 1)
    r[N] = list(range(1, N + 1))
    for a in range(N - 1, 0, -1):
        cur = [a + 1]
        while cur[-1] != N:
            q = r[cur[-1]]
            cur.append(q[a % len(q)])      # x*(a+1), 0-based index a
        r[a] = cur
    return r

def entry(r, a, b):
    return r[a][(b - 1) % len(r[a])]

def check():
    per = []
    for n in range(13):
        r = rows(n); N = 1 << n
        per.append(len(r[1]) if n else 1)
        if n <= 5:
            f = lambda a, b: entry(r, a, b)
            assert all(f(a, f(b, c)) == f(f(a, b), f(a, c))
                       for a in range(1, N+1) for b in range(1, N+1) for c in range(1, N+1))
        if n >= 5:
            z = [entry(r, 1, 16) == N, entry(r, 2, 16) == N, entry(r, 5, 8) == N]
            assert len(set(z)) == 1, (n, z)
            b = entry(r, entry(r, entry(r, 13, 14), 12), 7)
            print(f"A_{n}: 1*16 zero={z[0]}  11*16 zero={entry(r,11,16)==N}"
                  f"  13 period={len(r[13])}  (((13*14)*12)*7)*64 zero={entry(r,b,64)==N}")
    print("first-row periods A_0..A_12:", per)
    assert per == [1, 1, 2, 4, 4, 8, 8, 8, 8, 16, 16, 16, 16]
    print("all checks passed")

if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["periods"]:
        for n in range(int(a[1]) + 1): print(n, len(rows(n)[1]))
    elif a[:1] == ["row"]: print(*rows(int(a[1]))[int(a[2])])
    elif a[:1] == ["entry"]: print(entry(rows(int(a[1])), int(a[2]), int(a[3])))
    elif a[:1] == ["check"]: check()
    else: print(__doc__)
