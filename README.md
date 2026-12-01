### Exact Algebraic Identities for Arbitrary Fortune, Disadvantage, Rounding & Threshold Policy

Let $`n \ge 1`$ agents each roll $`d \ge 1`$ independent fair $`s`$-sided dice ($`s \ge 2`$), giving $`K = n \cdot d`$ total rolls $`X_1, \dots, X_K \sim \mathrm{Unif}\{1,\dots,s\}`$, with:
- Fortune (highest): $`M_{K,s} = \max(X_1, \dots, X_K)`$
- Misfortune (lowest): $`L_{K,s} = \min(X_1, \dots, X_K)`$

#### 1. Exact Finite-$`s`$ Expectation (Telescoping & Birthday-Paradox + Gap-Symmetry)

```math
\begin{aligned}
\mathbb{E}[M_{K,s}]
  &= s - \frac{1}{s^K} \sum_{j=1}^{s-1} j^K \\
  &= \frac{s+1}{s^K} \sum_{r=1}^{\min(K,s)} \frac{r}{r+1} \, s^{\underline{r}} \, \begin{Bmatrix} K \\ r \end{Bmatrix}
\end{aligned}
```

where $`s^{\underline{r}} = s(s-1)\cdots(s-r+1)`$ and $`\begin{Bmatrix} K \\ r \end{Bmatrix}`$ is the Stirling number of the second kind. By reflection symmetry $`X_i \mapsto s + 1 - X_i`$:

```math
\mathbb{E}[L_{K,s}] = (s + 1) - \mathbb{E}[M_{K,s}] = 1 + \frac{1}{s^K} \sum_{j=1}^{s-1} j^K
```

Closed form for $`d = 2`$ ($`K = 2`$, arbitrary $`s \ge 1`$):

```math
\mathbb{E}[M_{2,s}] = \frac{s(4s + 3) - 1}{6s}, \qquad \mathbb{E}[L_{2,s}] = \frac{s(2s + 3) + 1}{6s}
```

Standupmaths / Parker asymptotic limit (fixed $`K`$, $`s \to \infty`$, Birthday ties vanish as $`O(K^2/s)`$):

```math
\lim_{s \to \infty} \frac{\mathbb{E}[M_{K,s}]}{s} = \frac{K}{K + 1}, \qquad \lim_{s \to \infty} \frac{\mathbb{E}[L_{K,s}]}{s} = \frac{1}{K + 1}
```

#### 2. Exact Integer $`m`$-ary Floor Rounding Identity

```math
\mathbb{E}\bigl[\lfloor M_{K,s} / m \rfloor\bigr] = \sum_{t=1}^{\lfloor s / m \rfloor} \Bigl(1 - \bigl((m t - 1) / s\bigr)^K\Bigr)
```

Exact closed form for half-rounding ($`m = 2, K = 2`$, arbitrary $`s \ge 1`$):

```math
\mathbb{E}\bigl[\lfloor M_{2,s} / 2 \rfloor\bigr] = \begin{cases} \dfrac{2s^2 + 1}{6s} & \text{if } s \equiv 0 \pmod 2, \\[8pt] \dfrac{s^2 - 1}{3s} & \text{if } s \equiv 1 \pmod 2. \end{cases}
```

#### 3. Exact Constructive Threshold, Duel Deadline & 4-Outcome Policy (PF1e / D&D 3.5e & PF2e)

For a PF1e / D&D 3.5e attack vs. target $`T`$ (Nat-1 auto-miss, Nat-$`s`$ auto-hit, threat range $`[t_{\mathrm{crit}}, s]`$, confirmation prob $`p_{\mathrm{conf}}`$, multiplier $`m_{\mathrm{crit}} \in \{2,3,4\}`$, base damage $`d_0`$):

```math
\mathbb{E}[D(M_{K,s})] = d_0 \sum_{x=\min(s,\max(2,T))}^{s} \frac{x^K - (x-1)^K}{s^K} \bigl(1 + (m_{\mathrm{crit}} - 1)\, p_{\mathrm{conf}} \, \mathbf{1}_{[x \ge t_{\mathrm{crit}}]}\bigr)
```

For finite-horizon duel bar $`h \in \mathbb{N}`$ and finite HP buffer $`K_{\mathrm{you}}`$ (Bar-Bounded Cap-Safe Survival):

```math
V_h(\pi) = \mathbb{P}\bigl(\mathrm{TTK}_{\mathrm{enemy}}(\pi) \le h \;\land\; \mathrm{TTK}_{\mathrm{enemy}}(\pi) < \mathrm{TTK}_{\mathrm{you}}(\pi) \;\land\; \max_{0 \le t \le h} \mathrm{Backlog}_t < K_{\mathrm{you}}\bigr)
```

For PF2e 4-outcome checks ($`T = \mathrm{DC} - \mathrm{mod}`$, payoffs $`w_0 \le w_1 \le w_2 \le w_3`$, $`\deg_{\mathrm{raw}}(x,T) = \mathbf{1}_{[x > T-10]} + \mathbf{1}_{[x \ge T]} + \mathbf{1}_{[x \ge T+10]}`$):

```math
\begin{aligned}
c_1(s, T) &= \mathrm{clamp}_{[0,s]}(T - 10) + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 1]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 0]} \\
c_2(s, T) &= \mathrm{clamp}_{[0,s]}(T - 1)  + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 2]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 1]} \\
c_3(s, T) &= \mathrm{clamp}_{[0,s]}(T + 9)  + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 3]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 2]}
\end{aligned}
```

```math
\mathbb{E}\bigl[w(\deg(M_{K,s}, T))\bigr] = w_3 - \frac{(w_3 - w_2)c_3^K + (w_2 - w_1)c_2^K + (w_1 - w_0)c_1^K}{s^K}
```

Exact division-free Fortune ($`d=2`$) vs. flat bonus $`+b`$ ($`T \mapsto T - b`$) decision rule:

```math
s\bigl(s w_3 - (w_3-w_2)c_3(s, T-b) - (w_2-w_1)c_2(s, T-b) - (w_1-w_0)c_1(s, T-b)\bigr) < s^2 w_3 - (w_3-w_2)c_3(s,T)^2 - (w_2-w_1)c_2(s,T)^2 - (w_1-w_0)c_1(s,T)^2
```
