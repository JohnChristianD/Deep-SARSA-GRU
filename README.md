### Constructive Payoff-and-Deadline Replacement for All D&D 3.0 / 3.5e / PF1e Mechanics

Never evaluate a game mechanic at its average roll ($`f(\mathbb{E}[X])`$). Evaluate the exact rational payoff functional $`\mathbb{E}[\Phi(X)]`$ directly on the discrete roll distribution $`p(x)`$, then optimize finite-horizon survival against ruin.

#### 1. Universal Single-Action Payoff Functional (Attacks, Crits, Saves, SR, Concealment, DR, Skills)

Let $`X \in \{1,\dots,s\}`$ have discrete PMF $`p(x)`$ (standard $`1/s`$, Fortune, Misfortune, or rolled sum), with independent binary gates $`g_{\mathrm{SR}}`$ (Spell Resistance pass probability) and $`g_{\mathrm{miss}}`$ (concealment / miss-chance pass probability), flat damage reduction or energy resistance $`R \ge 0`$, and target threshold $`T`$:

```math
\mathbb{E}[\Phi] = g_{\mathrm{SR}} \, g_{\mathrm{miss}} \sum_{x=1}^{s} p(x) \, \Phi(x)
```

where the piecewise outcome map $`\Phi(x)`$ instantiates every D&D 3.x / PF1e mechanic:

- **Skill / Ability / Concentration / Caster-Level / CMB Check** (no auto-1 or auto-20 except PF1e CMB):
```math
\Phi_{\mathrm{check}}(x) = u_{\mathrm{pass}} \, \mathbf{1}_{[x \ge T]} + u_{\mathrm{fail}} \, \mathbf{1}_{[x < T]}
```

- **Attack Roll with Threat Range $`[t_{\mathrm{crit}}, s]`$, Confirmation Prob $`p_{\mathrm{conf}}`$, and Multiplier $`m_{\mathrm{crit}} \in \{2,3,4\}`$** (Nat-1 auto-miss, Nat-$`s`$ auto-hit):
```math
\Phi_{\mathrm{atk}}(x) = \mathbf{1}_{[x > 1]} \, \mathbf{1}_{[x \ge T \lor x = s]} \Bigl( \max(0, D - R) + \mathbf{1}_{[x \ge t_{\mathrm{crit}}]} \, p_{\mathrm{conf}} \bigl(\max(0, m_{\mathrm{crit}} D - R) - \max(0, D - R)\bigr) \Bigr)
```

- **Saving Throw (Negates, Save-or-Die, or Save-for-Half)** with enemy save success prob $`q_{\mathrm{save}} = \sum_{y=2}^{s} p_{\mathrm{enemy}}(y)\,\mathbf{1}_{[y \ge T_{\mathrm{DC}} \lor y = s]}`$:
```math
\Phi_{\mathrm{save}} = (1 - q_{\mathrm{save}})\, u_{\mathrm{fail}} + q_{\mathrm{save}} \, u_{\mathrm{pass}}, \qquad u_{\mathrm{pass}}^{\mathrm{half}} = \max\!\bigl(0,\, \lfloor D / 2 \rfloor - R\bigr)
```

- **Iterative Full-Attack Sequence** ($`k = 1 \dots N_{\mathrm{atk}}`$ swings at descending BAB thresholds $`T_k = T_1 + 5(k-1)`$): sum $`\mathbb{E}[\Phi_{\mathrm{atk}}^{(k)}]`$ (or convolve the discrete damage PMFs when checking exact kill probabilities).

#### 2. Multi-Round Combat & $G/G/1/K$ Replacement (Bar-Bounded Cap-Safe Survival)

Let $`K_{\mathrm{you}}`$ be your finite HP / save-survival buffer, $`h`$ the round horizon bar, and $`B_t`$ the cumulative damage/incapacitation load at round $`t`$. Replace unbounded $`\min \mathbb{E}[\mathrm{TTK}_{\mathrm{enemy}}]`$ with:

```math
\pi^* = \arg\max_{\pi} \; \mathbb{P}\!\Bigl(\mathrm{TTK}_{\mathrm{enemy}}(\pi) \le h \;\land\; \mathrm{TTK}_{\mathrm{enemy}}(\pi) < \mathrm{TTK}_{\mathrm{you}}(\pi) \;\land\; \max_{0 \le t \le h} B_t(\pi) < K_{\mathrm{you}}\Bigr)
```

Across multiple active enemies $`i \in \{1,\dots,m\}`$ generating incoming arrival threat rates $`\lambda_i`$ and deadlines $`D_i`$, focus fire by **Generalized $`c\mu`$ / Earliest Lethal Deadline** rather than raw SRPT ($`\arg\min \mathbb{E}[\mathrm{TTK}_i]`$):

```math
\text{Target priority} = \arg\max_i \frac{\lambda_i}{\mathbb{E}[\mathrm{TTK}_i]} \qquad \text{(breaking ties to smallest slack } D_i - \mathrm{TTK}_i\text{)}
```
