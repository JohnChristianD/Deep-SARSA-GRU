

---

### Exact Intuitionistic Analytical Solution to the Arbitrary PF2e Fortune Problem (Diagnostic-Only)

### Exact Algebraic Identities for Arbitrary Fortune / Disadvantage / Rounding / PF2e 4-Outcome Policy

Let $n \ge 1$ agents each roll $d \ge 1$ independent fair $s$-sided dice ($s \ge 2$), giving $K = n \cdot d$ total rolls $X_1, \dots, X_K \sim \mathrm{Unif}\{1,\dots,s\}$, with:
  M_{K,s} = max(X_1, ..., X_K)    (Fortune / Advantage),
  L_{K,s} = min(X_1, ..., X_K)    (Misfortune / Disadvantage).

1. Exact Finite-s Expectation (Telescoping & Birthday-Paradox + Gap-Symmetry Identity):

  E[M_{K,s}] = s - (1 / s^K) * sum_{j=1}^{s-1} j^K
             = ((s + 1) / s^K) * sum_{r=1}^{min(K,s)} (r / (r + 1)) * s^{underline r} * Stirling2(K, r)

  where s^{underline r} = s * (s - 1) * ... * (s - r + 1), and Stirling2(K, r) is the Stirling number of the second kind.
  Dual Misfortune (Reflection Symmetry X_i -> s + 1 - X_i):

  E[L_{K,s}] = (s + 1) - E[M_{K,s}]
             = 1 + (1 / s^K) * sum_{j=1}^{s-1} j^K

  Closed Form for d = 2 (K = 2, arbitrary s >= 1):

  E[M_{2,s}] = (s * (4 * s + 3) - 1) / (6 * s)
  E[L_{2,s}] = (s * (2 * s + 3) + 1) / (6 * s)

  Parker / StandupMaths Asymptotic Limit (fixed K, s -> infinity, Birthday ties vanish as O(K^2 / s)):

  lim_{s -> infinity} (E[M_{K,s}] / s) = K / (K + 1)
  lim_{s -> infinity} (E[L_{K,s}] / s) = 1 / (K + 1)

2. Exact Integer m-ary Floor Rounding Identity (Arbitrary m >= 1, K >= 1, s >= 1):

  E[ floor(M_{K,s} / m) ] = sum_{t=1}^{floor(s / m)} (1 - ((m * t - 1) / s)^K)

  Exact Closed Form for Half-Rounding (m = 2, K = 2, arbitrary s >= 1):

  E[ floor(M_{2,s} / 2) ] = (2 * s^2 + 1) / (6 * s)   if s mod 2 == 0
                          = (s^2 - 1) / (3 * s)       if s mod 2 == 1

3. Exact PF2e 4-Outcome Check Expectation & Fortune-vs-Bonus Policy (Arbitrary s >= 2, T = DC - mod, payoffs w0 <= w1 <= w2 <= w3):

  Let raw_deg(x, T) = 1_{x > T - 10} + 1_{x >= T} + 1_{x >= T + 10}   in {0, 1, 2, 3}.
  Adjusted degree deg(x, T) applies Nat-s (+1, capped at 3) and Nat-1 (-1, floored at 0).
  The exact cumulative counts c_{g+1}(s, T) = |{ x in {1..s} : deg(x, T) <= g }| for g in {0, 1, 2} are O(1):

  c_1(s, T) = clamp(T - 10, 0, s) + 1_{raw_deg(1, T) == 1} - 1_{raw_deg(s, T) == 0}
  c_2(s, T) = clamp(T -  1, 0, s) + 1_{raw_deg(1, T) == 2} - 1_{raw_deg(s, T) == 1}
  c_3(s, T) = clamp(T +  9, 0, s) + 1_{raw_deg(1, T) == 3} - 1_{raw_deg(s, T) == 2}

  Exact Expectation for K Fortune Dice:

  E[ w(deg(M_{K,s}, T)) ] = w3 - ( (w3 - w2)*c_3^K + (w2 - w1)*c_2^K + (w1 - w0)*c_1^K ) / s^K

  Exact Division-Free Decision Policy (d = 2 Fortune vs. Flat Bonus +b, where +b shifts T -> T - b):

  Fortune(s, T) > Bonus(s, T, b)  <==>
    s * (s*w3 - (w3 - w2)*c_3(s, T - b) - (w2 - w1)*c_2(s, T - b) - (w1 - w0)*c_1(s, T - b))
      < s^2 * w3 - (w3 - w2)*c_3(s, T)^2 - (w2 - w1)*c_2(s, T)^2 - (w1 - w0)*c_1(s, T)^2
