## Key Formulas

- Characteristic polynomial (subset form):
  $$
  \chi_{\mathrm{M}}(\lambda) = \sum_{I \subseteq E} (-1)^{|I|} \lambda^{\operatorname{crk}(I)}.
  $$

- Characteristic polynomial (flat form):
  $$
  \chi_{\mathrm{M}}(\lambda) = \sum_{F \text{ flat}} \mu_{\mathrm{M}}(\varnothing, F)\,\lambda^{\operatorname{crk}(F)}.
  $$

- Reduced characteristic polynomial and flag coefficients:
  $$
  \overline{\chi}_{\mathrm{M}}(\lambda) = \frac{\chi_{\mathrm{M}}(\lambda)}{\lambda - 1}
  = \sum_{k=0}^{r} (-1)^k \mu^k(\mathrm{M})\,\lambda^{r-k},
  \qquad
  \mu^k(\mathrm{M}) = |\mathrm{D}_k(\mathrm{M})|.
  $$

- Chow ring presentation (Feichtner–Yuzvinsky):
  $$
  A^*(\mathrm{M}) = S_{\mathrm{M}}/(I_{\mathrm{M}} + J_{\mathrm{M}}),
  \qquad
  S_{\mathrm{M}} = \mathbb{R}[x_F \mid F \text{ nonempty proper flat}],
  $$
  $$
  I_{\mathrm{M}} = \langle x_{F_1}x_{F_2} \mid F_1, F_2 \text{ incomparable flats} \rangle,
  \qquad
  J_{\mathrm{M}} = \left\langle \sum_{i \in F} x_F - \sum_{j \in F} x_F \;\middle|\; i \neq j \in E \right\rangle.
  $$

- Distinguished divisor classes:
  $$
  \alpha_{\mathrm{M}} = \sum_{i \in F} x_F,
  \qquad
  \beta_{\mathrm{M}} = \sum_{i \notin F} x_F,
  $$
  where the sums run over nonempty proper flats $F$ and are independent of the chosen element $i \in E$.

We write $\operatorname{Chow}(F)$ (implemented as `MatroidChowGenerator[F]`) for the generator $x_F$ corresponding to the flat $F$.

- Degree map and intersection pairing:
  $$
  \deg \colon A^r(\mathrm{M}) \longrightarrow \mathbb{Z},
  \qquad
  \deg(x_{F_1}\cdots x_{F_r}) = 1 \text{ for every maximal flag } \varnothing \subsetneq F_1 \subsetneq \cdots \subsetneq F_r \subsetneq E.
  $$

- The product $x_{F_1}\cdots x_{F_r}$ has nonzero degree if and only if the flats form an initial descending flag with $\operatorname{rk}(F_i)=i$ for all $i$, in which case the degree equals $1$.

- For symbolic expressions, interpret $x_{F_1}^{e_1}\cdots x_{F_k}^{e_k}$ as repeated factors of $\operatorname{Chow}(F_i)$. The degree vanishes unless the total exponent sum equals $r$ and the multiset of flats refines to a maximal chain.

- Hodge–Riemann realisation of the reduced characteristic polynomial:
  $$
  \mu^k(\mathrm{M}) = \deg\!\left(\alpha_{\mathrm{M}}^{\,r-k} \beta_{\mathrm{M}}^{\,k}\right) \quad \text{for } 0 \leq k \leq r.
  $$

- Bergman fan rays (ambient subspace $\mathbf{1}^\perp \subset \mathbb{R}^{E}$):
  $$
  v_F = \mathbf{e}_F - \frac{|F|}{|E|}\mathbf{e}_E,
  \qquad
  \mathbf{e}_F = \sum_{i \in F} \mathbf{e}_i.
  $$

- Fundamental Minkowski weight on maximal cones (flags $\mathscr{F}$):
  $$
  \omega_{\mathrm{M}}(\sigma_{\mathscr{F}}) =
  \begin{cases}
    1 & \text{if } \mathscr{F} \text{ is a maximal flag of nonempty proper flats},\\
    0 & \text{otherwise}.
  \end{cases}
  $$

- α/β piecewise-linear classes on the Bergman fan rays:
  $$
  \alpha_{\mathrm{M}}(v_F) =
  \begin{cases}
    1 & \text{if } i \in F,\\
    0 & \text{otherwise},
  \end{cases}
  \qquad
  \beta_{\mathrm{M}}(v_F) =
  \begin{cases}
    0 & \text{if } i \in F,\\
    1 & \text{otherwise}.
  \end{cases}
  $$

- Restriction, contraction, truncation rank functions:
  $$
  \mathrm{rk}_{\mathrm{M}|S}(I) = \mathrm{rk}_{\mathrm{M}}(I),
  \qquad
  \mathrm{rk}_{\mathrm{M}/S}(I) = \mathrm{rk}_{\mathrm{M}}(I \cup S) - \mathrm{rk}_{\mathrm{M}}(S),
  $$
  $$
  \mathrm{rk}_{\mathrm{tr}_t(\mathrm{M})}(I) = \min(\mathrm{rk}_{\mathrm{M}}(I), t).
  $$

- Direct sum characteristic polynomial:
  $$
  \chi_{\mathrm{M}_1 \oplus \mathrm{M}_2}(\lambda) = \chi_{\mathrm{M}_1}(\lambda)\,\chi_{\mathrm{M}_2}(\lambda).
  $$

- Deletion–contraction recurrence:
  $$
  \chi_{\mathrm{M}}(\lambda) =
  \begin{cases}
    \chi_{\mathrm{M} \setminus e}(\lambda) & \text{if $e$ is a loop},\\[4pt]
    (\lambda - 1)\,\chi_{\mathrm{M} / e}(\lambda) & \text{if $e$ is a coloop},\\[4pt]
    \chi_{\mathrm{M} \setminus e}(\lambda) - \chi_{\mathrm{M} / e}(\lambda) & \text{otherwise}.
  \end{cases}
  $$
