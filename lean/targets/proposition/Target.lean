import Mathlib

open scoped BigOperators Topology Matrix

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → Odd d →
    let angle (i : Fin 2) : ℝ :=
      if i = 0 then Real.pi / 4 else Real.pi * (1 + (6 : ℝ)) / 4
    let coin (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]
    let step (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) : ZMod d → Fin 2 × Fin 2 → ℂ :=
      fun n c =>
        let predecessor := n + (if c.1 = 0 then 1 else -1)
        ∑ b : Fin 2, (coin (angle c.2) c.1 b : ℂ) * ψ predecessor (c.2, b)
    let initial : ZMod d → Fin 2 × Fin 2 → ℂ :=
      fun n _ => if n = 0 then (1 : ℂ) / 2 else 0
    let probability (n : ZMod d) (t : ℕ) : ℝ :=
      ∑ c : Fin 2 × Fin 2, Complex.normSq (((step^[t]) initial) n c)
    ∀ n : ZMod d,
      Filter.Tendsto (fun T : ℕ =>
        (∑ t ∈ Finset.range T, probability n (t + 1)) / (T : ℝ))
        Filter.atTop (nhds (1 / (d : ℝ)))
