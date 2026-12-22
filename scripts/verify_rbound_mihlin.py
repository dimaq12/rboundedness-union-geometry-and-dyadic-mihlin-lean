#!/usr/bin/env python3
"""Numerical checks for the statements on R-bounds, Gaussian bounds and dyadic multipliers."""
import json, os, sys
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad
from scipy.special import erf

rng = np.random.default_rng(7); C = {}
def check(name, ok, **d): C[name] = dict(passed=bool(ok), **d); print(name, "PASS" if ok else "FAIL", flush=True)

# 1. reciprocal symbol f(t) = u^2/sin^4 u, u = pi t/2
f = lambda t: (np.pi*t/2)**2/np.sin(np.pi*t/2)**4
u = brentq(lambda v: np.tan(v)-2*v, 1.0, 1.5, xtol=1e-15); ts = 2*u/np.pi; fs = f(ts); A = np.pi**2/4
t = np.linspace(.5, 1, 2_000_001); F = f(t); V1 = np.abs(np.diff(F)).sum(); V2 = np.abs(np.diff(F**2)).sum()
check("reciprocal_symbol", abs(f(.5)-A) < 1e-12 and abs(f(1.)-A) < 1e-12 and abs(F.min()-fs) < 1e-10
      and abs(V1-2*(A-fs)) < 1e-8 and abs(V2-2*(A**2-fs**2)) < 1e-8,
      u_star=u, t_star=ts, f_star=fs, variation_f=V1, norm_f=A+V1, norm_f_squared=(A+V1)**2,
      variation_f2=V2, norm_f2=A**2+V2)
check("norm_f2_below_11_1", A**2+V2 < 11.1, value=A**2+V2)
check("minimum_bound_1_376", (u/np.sin(u)**2) > 1.376 and 3*A**2-2*1.376**4 < 11.1, value=u/np.sin(u)**2, total=3*A**2-2*1.376**4)

# 2. translation averages of the dyadic differences are multipliers with symbol |sigma-hat|^2 -> psi
psi = lambda s: np.sin(np.pi*s/2)**4/(np.pi*s/2)**2 if s else 0.
def averaged(N, L, k):
    G = np.exp(2j*np.pi*k*np.arange(N)/N); out = 0
    for s in range(N):
        H = G[(np.arange(N)+s) % N].reshape(-1, L); sg = np.r_[np.ones(L//2), -np.ones(L//2)]
        D = ((H*sg).mean(1)[:, None]*sg).ravel(); out = out + D[(np.arange(N)-s) % N]
    return out/N/G
err = 0; lim = 0
for N, L, k in ((32, 32, 1), (32, 8, 3), (64, 16, 4), (64, 64, 0), (64, 32, -3)):
    v = averaged(N, L, k); sg = np.r_[np.ones(L//2), -np.ones(L//2)]
    err = max(err, np.abs(v-abs(np.mean(sg*np.exp(2j*np.pi*k*np.arange(L)/N)))**2).max())
for k in (1, 2, 3, 5): 
    N = 2**16; L = N//4; sg = np.r_[np.ones(L//2), -np.ones(L//2)]
    lim = max(lim, abs(abs(np.mean(sg*np.exp(2j*np.pi*k*np.arange(L)/N)))**2-psi(k/4)))
check("averaged_differences_symbol", err < 1e-12 and lim < 1e-7, identity_error=err, limit_error=lim)

# 3. gamma_2 of the coordinate functionals of l^inf_n
def Emax(w): 
    w = np.asarray(w, float); w = w[w > 0]
    return quad(lambda s: 1-np.prod(erf(np.sqrt(s/(2*w)))), 0, 100*w.max(), limit=400, points=[w.max(), 10*w.max()])[0]
rows = []; ok = True
for n in (2, 3, 4, 5, 8, 16, 64, 256, 4096):
    e = Emax(np.ones(n)); g = np.sqrt(n/e); lo = np.sqrt(3*n/(8*np.log(2*n))); hi = np.sqrt(4*n/np.log(n))
    ok &= lo <= g <= hi; rows.append(dict(n=n, E_max=e, gamma2=g, lower=lo, upper=hi, R2=np.sqrt(n)))
check("gamma2_two_sided", ok, table=rows)
best = 0
for n in (2, 4, 8):
    for _ in range(200):
        w = rng.dirichlet(np.ones(n))*n; best = max(best, (n/Emax(w))/(n/Emax(np.ones(n))))
check("equal_weights_are_extremal", best <= 1+1e-7, largest_ratio=best)

# 4. rank-one factorisation: tensorised extremisers, X = l^inf_2, Y = l^1_2
# E(|g1|+|g2|)^2 = 2+4/pi and E max(g1^2,g2^2) = 1+2/pi, so on the unit vectors the ratios multiply to sqrt(2).
li = lambda z: abs(z).max(1); l1 = lambda z: abs(z).sum(1)
ty = np.sqrt((2+4/np.pi)/2); co = np.sqrt(2/(1+2/np.pi))
Z = rng.normal(size=(400000, 2, 2)); num = np.sqrt(np.mean(l1(Z.sum(1))**2)); den = np.sqrt(np.mean(li(Z.sum(2))**2))
check("rank_one_tensorisation", abs(ty*co-np.sqrt(2)) < 1e-12 and abs(num/den-np.sqrt(2)) < 5e-3, sampled=num/den, product=ty*co, note="Monte Carlo, fixed seed")

# 5. union estimate for the families {a_k I}, I : l^q_6 -> l^p_6, p <= 2 <= q, signs +-1 (exact enumeration).
# Type p of l^p and cotype q of l^q hold with constant 1 and R_p({a_k I}) <= a_k 6^(1/p-1/q).
def union(p, q, sizes):
    d = sum(sizes); E = np.array([[1 if (m >> i) & 1 else -1 for i in range(d)] for m in range(2**d)], float)
    r = 1/(1/p-1/q); lab = np.repeat(np.arange(len(sizes)), sizes); a = rng.uniform(.2, 2, len(sizes))
    X = rng.normal(size=(d, 6)); m = lambda v, s: np.mean(np.sum(abs(E@v)**s, 1))**(1/s)
    return m(a[lab][:, None]*X, p)/((a**r).sum()**(1/r)*6**(1/r)*m(X, q))
v = max(union(p, q, (2, 3, 3)) for p, q in ((1.2, 3), (1.5, 4), (1, 2)) for _ in range(20))
check("union_estimate_lp_lq", v <= 1, largest_ratio=v)

# 5a. q = infinity, r = p, with the same moment p on both sides: {a_k I}, I : l^inf_6 -> l^p_6, R_p({a_k I}) <= a_k 6^(1/p).
def union_top(p, sizes):
    d = sum(sizes); E = np.array([[1 if (m >> i) & 1 else -1 for i in range(d)] for m in range(2**d)], float)
    lab = np.repeat(np.arange(len(sizes)), sizes); a = rng.uniform(.2, 2, len(sizes)); X = rng.normal(size=(d, 6))
    out = np.mean(np.sum(abs(E@(a[lab][:, None]*X))**p, 1))**(1/p); inp = np.mean(abs(E@X).max(1)**p)**(1/p)
    return out/((a**p).sum()**(1/p)*6**(1/p)*inp)
v = max(union_top(p, (2, 3, 3)) for p in (1, 1.3, 1.7, 2) for _ in range(20))
check("union_estimate_equal_moments", v <= 1, largest_ratio=v)

# 5b. the families {a_k x(k) e_k} from l^q to l^p: the quotient of the norms at Hoelder's extremal vector is |a|_r,
# and with a_k = 1 it is N^(1/r), which is unbounded in the number N of families.
def diagonal(p, q, a):
    r = 1/(1/p-1/q) if q < np.inf else p; t = a**(r/q) if q < np.inf else np.ones(len(a))
    n = (t**q).sum()**(1/q) if q < np.inf else t.max()
    return ((a*t)**p).sum()**(1/p)/n, (a**r).sum()**(1/r)
pairs = ((1, 2), (1.2, 3), (1.5, 4), (1, np.inf), (1.5, np.inf), (2, np.inf))
e = max(abs(np.subtract(*diagonal(p, q, rng.uniform(.1, 2, N)))) for p, q in pairs for N in (1, 5, 50))
g = [diagonal(1.5, np.inf, np.ones(N))[0]/N**(1/1.5) for N in (10, 100, 1000)]
check("union_estimate_attained", e < 1e-10 and max(abs(np.array(g)-1)) < 1e-12, largest_error=e)

# 6. bilinear multiplier estimate for scalars, p = 2: here every constant is one
def wnorm(m): return max([abs(m[2**(j-1)+1 if j else 1])+sum(abs(m[k]-m[k-1]) for k in range(2**(j-1)+2 if j else 2, 2**j+1)) for j in range(7)])
r = 0
for _ in range(200):
    m = np.cumsum(rng.normal(size=66)*rng.integers(0, 2, 66)); M = wnorm(m); r = max(r, abs(m[1:65]).max()/(11.1*M))
check("multiplier_p2_scalar", r <= 1, largest_ratio=r)
check("interval_projection", all((1 if l <= k <= b else 0) == (np.sign(2*k-2*l+1)-np.sign(2*k-2*b-1))/2
      for l in range(-4, 5) for b in range(l-1, 6) for k in range(-9, 10)))

# 7. exponent two, complex scalars: the Haar and conjugation constants are one (Bessel and Parseval)
def haar_ratio(K, F):
    N = 2**K; e = 0
    for i in range(K):
        L = 2**(K-i); sg = np.r_[np.ones(L//2), -np.ones(L//2)]; e += np.sum(abs((F.reshape(-1, L)*sg).mean(1))**2)*L
    return e/np.sum(abs(F)**2)
q = [haar_ratio(K, rng.normal(size=2**K)+1j*rng.normal(size=2**K)) for K in range(1, 9) for _ in range(20)]
F = rng.normal(size=256); check("haar_constant_p2", max(q) <= 1+1e-12 and abs(haar_ratio(8, F-F.mean())-1) < 1e-12,
      largest_ratio=max(q), mean_zero_ratio=haar_ratio(8, F-F.mean()))

out = dict(all_passed=all(c["passed"] for c in C.values()), checks=C)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rbound_mihlin_verification.json"), "w"), indent=1, default=float)
print("ALL PASS" if out["all_passed"] else "FAILURES"); sys.exit(not out["all_passed"])
