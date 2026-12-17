# A $\frac{249}{200}$ rounding bound for ring loading

This Lean project proves two uniform estimates for the [ring loading problem](https://teorth.github.io/optimizationproblems/constants/95a.html). The [working paper and original verification archive](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7) supply the mathematical argument and separate checks.

## What is proved

For any finite list of nonnegative real pairs with $u_i+v_i\le 1$, one vector with entries $z_i\in\{-u_i,v_i\}$ satisfies

$$
\max_{0\le k\le m}\left|\sum_{i=1}^{k}z_i-\sum_{i=k+1}^{m}z_i\right|\le\frac{249}{200}.
$$

On an undirected cycle, take any real fractional routing with individual demands at most $D$. There is an unsplit routing of those demands for which **each edge** has load at most its previous load plus $\frac{249}{200}D$. This holds for a single simultaneous routing, even if the initial routing is suboptimal.

The proof adapts [Jing Qian's two-reference construction and Lean code](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee) and develops the winding argument of [the earlier version](https://github.com/kryptonite309/ring-loading-459-368/tree/6ff2b3e7576f5117ea0c0bcc286e271b70d396a6). Separating the period from the descent threshold and switching tests through an intermediate real label give the smaller coefficient. No sharpness or running-time claim is made.

## Audit the claims

Read [Challenge.lean](Challenge.lean) first. Its two intentional proof holes specify the targets. [Solution.lean](Solution.lean) proves both via [C95/Main.lean](C95/Main.lean). The only allowed axioms are propositional extensionality, choice and quotient soundness. The lower example and infimum calculation in the working paper are outside these comparison targets.

Use the pinned Lean 4.36.0 release and Mathlib dependencies on a Linux system supporting the Lake Comparator sandbox. After obtaining the pinned dependencies and the Mathlib cache, run the following from the repository root.

~~~sh
lake build C95 Solution
lake env leanchecker --fresh -v Solution
lake comparator --config comparator.json
~~~

Jiarui Xu directed the project. ChatGPT and OpenAI Codex were used for proof discovery, parameter selection, Lean formalization, arithmetic checks, literature comparison and writing. The author checked the information and references in the 95a catalogue submission. See [formalization.yaml](formalization.yaml) for the roles of the tools and the scope of review. The [MIT license](LICENSE) covers this source distribution. The original notices are retained.
