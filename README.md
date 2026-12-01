

---

### Exact Intuitionistic Analytical Solution to the Arbitrary PF2e Fortune Problem (Diagnostic-Only)

Let there be an unknown arbitrary number of agents $a \ge 1$, dice $d \ge 1$ per agent ($m = a d$ pooled dice, or $m = d$ per check), and die sides $s \ge 1$, with i.i.d. $X_i \sim \mathrm{Unif}\{1,\dots,s\}$ and $M_m = \max_{1 \le i \le m} X_i$. All calculations live purely inside constructive $(\mathbb{N}, \mathbb{Q})$ arithmetic (no $\mathbb{R}$, no ZFC, no truncated approximation):

1. **Symmetry + Discrete Rounding conditioned on $c$ distinct values:**
   Suppose the $m$ rolls take exactly $c \in \{1, \dots, \min(m, s)\}$ distinct values in $\{1,\dots,s\}$. By **Symmetry** over $\binom{s}{c}$ subsets, the exact expected maximum is:
   $$\mathbb{E}[M_m \mid c \text{ distinct}] = \frac{1}{\binom{s}{c}} \sum_{k=c}^{s} k \binom{k-1}{c-1} = \frac{c \binom{s+1}{c+1}}{\binom{s}{c}} = \frac{c(s+1)}{c+1} = \underbrace{\frac{c}{c+1}s}_{\text{Symmetry}} + \underbrace{\frac{c}{c+1}}_{\text{Discrete Rounding}}$$
2. **Birthday Paradox Collision Induction ($W_m(c)$):**
   Let $W_m(c) = s^{\underline{c}}\left\{m \atop c\right\}$ count the outcomes in $\{1,\dots,s\}^m$ containing exactly $c$ distinct faces. By induction on the number of dice $m$:
   $$W_1(1) = s, \qquad W_{m+1}(c) = \underbrace{c \, W_m(c)}_{\text{Birthday collision}} + \underbrace{(s - c + 1) W_m(c - 1)}_{\text{Fresh face}}$$
   Summing over $c$ gives the **exact** constructive rational expectation in **$O(m^2)$ integer steps** (independent of $s$, working even for $s = 10^9$ or $m > s$):
   $$\mathbb{E}[M_m] = \frac{1}{s^m} \sum_{c=1}^{\min(m,s)} W_m(c) \cdot \frac{c(s+1)}{c+1} = s - \frac{1}{s^m} \sum_{j=0}^{s-1} j^m$$
   * **Why standard approximations miss higher-order ties:** By Faulhaber's identity,
     $$\mathbb{E}[M_m] = \underbrace{\frac{m}{m+1}s}_{\text{Symmetry } (r=0)} + \underbrace{\frac{1}{2}}_{\text{Rounding } (r=1)} - \underbrace{\frac{m}{12s}}_{\text{2-way Birthday tie } (r=2)} + \underbrace{0}_{r=3} - \sum_{t=2}^{\lfloor m/2 \rfloor} \frac{\binom{m+1}{2t} B_{2t}}{(m+1) s^{2t-1}}$$
     so the $1/s^2$ term vanishes identically ($B_3 = 0$) while $O(1/s^3)$ captures 3/4-way Birthday collisions (`+ m(m-1)(m-2)/(720 s^3)`).
   * **Multi-agent cases:**
     * *Party/collusive best roll ($m = a \cdot d$):* $E_1(a d, s)$.
     * *Sum of $a$ independent Fortune checks ($d$ dice each):* $a \cdot E_1(d, s)$ by linearity.
     * *Standard 2d20 PF2e Fortune ($a=1, d=2, s=20$):* $\frac{20(4\cdot 20 + 3) - 1}{6 \cdot 20} = \frac{553}{40} = 13.825$ exact (`fortune2dExactPair 20` in Agda).

---
