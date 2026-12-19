import Mathlib
import Target

noncomputable def kw_om (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

noncomputable def kw_chi (d : ℕ) (k m : ZMod d) : ℂ := kw_om d ^ (k * m).val

noncomputable def kw_ang (d : ℕ) (k : ZMod d) : ℝ := 2 * Real.pi * k.val / d

noncomputable def kw_D (d : ℕ) (k : ZMod d) : ℝ := Real.sqrt (2 - Real.sin (kw_ang d k) ^ 2)

noncomputable def kw_lam (d : ℕ) (p : ZMod d × Bool) : ℂ :=
  (((if p.2 then kw_D d p.1 else -kw_D d p.1) : ℝ) + Complex.I * (Real.sin (kw_ang d p.1) : ℝ)) /
    (Real.sqrt 2 : ℂ)

noncomputable def kw_wp (d : ℕ) (k : ZMod d) : Fin 2 × Fin 2 → ℂ := fun c =>
  if c.1 = c.2 then
    (if c.1 = 0 then
      1 / 4 + ((Real.cos (kw_ang d k) : ℂ) / 2 + Complex.I * (Real.sin (kw_ang d k) : ℂ) / 4) / (kw_D d k : ℂ)
    else
      1 / 4 + (-(Real.cos (kw_ang d k) : ℂ) / 2 + Complex.I * (Real.sin (kw_ang d k) : ℂ) / 4) / (kw_D d k : ℂ))
  else
    1 / 4 - Complex.I * (Real.sin (kw_ang d k) : ℂ) / (4 * (kw_D d k : ℂ))

noncomputable def kw_w (d : ℕ) (p : ZMod d × Bool) : Fin 2 × Fin 2 → ℂ := fun c =>
  if p.2 then kw_wp d p.1 c else 1 / 2 - kw_wp d p.1 c

noncomputable def kw_coin (c2 : Fin 2) (c1 b : Fin 2) : ℂ :=
  ((!![Real.cos (if c2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4),
      Real.sin (if c2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4);
      Real.sin (if c2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4),
      -Real.cos (if c2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4)] : Matrix (Fin 2) (Fin 2) ℝ) c1 b : ℂ)

noncomputable def kw_step (d : ℕ) (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) : ZMod d → Fin 2 × Fin 2 → ℂ :=
  fun n c => ∑ b : Fin 2, kw_coin c.2 c.1 b * ψ (n + if c.1 = 0 then 1 else -1) (c.2, b)

lemma kw_om_pow_d (d : ℕ) (hd : d ≠ 0) : kw_om d ^ d = 1 := by
  unfold kw_om
  rw [← Complex.exp_nat_mul]
  have : (d : ℂ) * (2 * Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma kw_om_ne_zero (d : ℕ) : kw_om d ≠ 0 := Complex.exp_ne_zero _

lemma kw_om_mod (d : ℕ) (hd : d ≠ 0) (a : ℕ) : kw_om d ^ (a % d) = kw_om d ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a d]
  rw [pow_add, pow_mul, kw_om_pow_d d hd, one_pow, mul_one]

lemma kw_om_pow_eq_of_modEq (d : ℕ) (hd : d ≠ 0) (a b : ℕ) (h : a ≡ b [MOD d]) :
    kw_om d ^ a = kw_om d ^ b := by
  rw [← kw_om_mod d hd a, ← kw_om_mod d hd b, h]

lemma kw_chi_add (d : ℕ) [NeZero d] (k m m' : ZMod d) :
    kw_chi d k (m + m') = kw_chi d k m * kw_chi d k m' := by
  unfold kw_chi
  rw [← pow_add]
  apply kw_om_pow_eq_of_modEq d (NeZero.ne d)
  rw [mul_add]
  unfold Nat.ModEq
  rw [ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ dvd_rfl

lemma kw_chi_one (d : ℕ) [NeZero d] (k : ZMod d) :
    kw_chi d k 1 = Complex.exp (Complex.I * (kw_ang d k : ℂ)) := by
  unfold kw_chi kw_om kw_ang
  rw [mul_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma kw_chi_neg_one (d : ℕ) [NeZero d] (k : ZMod d) :
    kw_chi d k (-1) = Complex.exp (-Complex.I * (kw_ang d k : ℂ)) := by
  unfold kw_chi kw_om kw_ang
  rw [mul_neg_one, ← Complex.exp_nat_mul]
  have hv : (((-k).val : ℤ) : ℂ) = if k = 0 then 0 else (d : ℂ) - (k.val : ℂ) := by
    rw [ZMod.neg_val]
    split_ifs with h
    · simp
    · have : k.val ≤ d := le_of_lt (ZMod.val_lt k)
      push_cast [Nat.cast_sub this]
      ring
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  by_cases h : k = 0
  · subst h
    simp
  · have hv2 : (((-k).val : ℕ) : ℂ) = (d : ℂ) - (k.val : ℂ) := by
      have := hv
      rw [ite_eq_right h] at this
      rw [show (((-k).val : ℕ) : ℂ) = (((-k).val : ℤ) : ℂ) from by push_cast; rfl, this]
    have hL : ((-k).val : ℂ) * (2 * Real.pi * Complex.I / d) =
        2 * Real.pi * Complex.I + (-Complex.I * (kw_ang d k : ℂ)) := by
      rw [hv2]
      unfold kw_ang
      push_cast
      field_simp
      ring
    rw [hL, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rfl
lemma kw_chi_sum (d : ℕ) [NeZero d] (m : ZMod d) :
    ∑ k : ZMod d, kw_chi d k m = if m = 0 then (d : ℂ) else 0 := by
  have hd : d ≠ 0 := NeZero.ne d
  by_cases hm : m = 0
  · subst hm
    simp [kw_chi]
  · rw [ite_eq_right hm]
    -- geometric sum
    have hprim : IsPrimitiveRoot (kw_om d) d := Complex.isPrimitiveRoot_exp d hd
    set ζ := kw_om d ^ m.val with hζ
    have hζ1 : ζ ≠ 1 := by
      intro h
      apply hm
      have := (hprim.pow_eq_one_iff_dvd m.val).mp h
      have hlt := ZMod.val_lt m
      have : m.val = 0 := Nat.eq_zero_of_dvd_of_lt this hlt
      exact (ZMod.val_eq_zero m).mp this
    have hterm : ∀ k : ZMod d, kw_chi d k m = ζ ^ k.val := by
      intro k
      unfold kw_chi
      rw [hζ, ← pow_mul]
      apply kw_om_pow_eq_of_modEq d hd
      unfold Nat.ModEq
      rw [ZMod.val_mul]
      rw [Nat.mul_comm]
      exact Nat.mod_mod _ _
    simp_rw [hterm]
    have hsum : (∑ k : ZMod d, ζ ^ k.val) = ∑ j ∈ Finset.range d, ζ ^ j := by
      apply Finset.sum_nbij (fun k => k.val)
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro a _ b _ h; exact ZMod.val_injective d h
      · intro j hj
        refine ⟨(j : ZMod d), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
      · intro k _; rfl
    rw [hsum]
    rw [geom_sum_eq hζ1]
    have : ζ ^ d = 1 := by
      rw [hζ, ← pow_mul, mul_comm, pow_mul, kw_om_pow_d d hd, one_pow]
    rw [this]
    simp
lemma kw_sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  simp

lemma kw_sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma kw_D_pos (d : ℕ) (k : ZMod d) : 0 < kw_D d k := by
  unfold kw_D
  apply Real.sqrt_pos.mpr
  nlinarith [Real.sin_sq_le_one (kw_ang d k)]

lemma kw_D_sq (d : ℕ) (k : ZMod d) : kw_D d k ^ 2 = 2 - Real.sin (kw_ang d k) ^ 2 := by
  unfold kw_D
  apply Real.sq_sqrt
  nlinarith [Real.sin_sq_le_one (kw_ang d k)]

lemma kw_coin_vals (c2 c1 b : Fin 2) : kw_coin c2 c1 b =
    (Real.sqrt 2 : ℂ)⁻¹ * (if c2 = 0 then (if c1 = 1 ∧ b = 1 then -1 else 1)
      else (if c1 = 0 ∧ b = 0 then 1 else -1)) := by
  have hc : Real.cos (Real.pi * (1 + 6) / 4) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 + 6) / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_four]
  have hs : Real.sin (Real.pi * (1 + 6) / 4) = -(Real.sqrt 2 / 2) := by
    rw [show Real.pi * (1 + 6) / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_four]
  have h2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
    push_cast
    rw [eq_comm, inv_eq_of_mul_eq_one_right]
    field_simp
    linear_combination kw_sqrt2_sq
  have hc' : Complex.cos (↑Real.pi * (7 / 4)) = ↑√2 * (1 / 2) := by
    rw [show (↑Real.pi * (7 / 4) : ℂ) = ((Real.pi * (1 + 6) / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, hc]; push_cast; ring
  have hs' : Complex.sin (↑Real.pi * (7 / 4)) = ↑√2 * (-1 / 2) := by
    rw [show (↑Real.pi * (7 / 4) : ℂ) = ((Real.pi * (1 + 6) / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, hs]; push_cast; ring
  have hh : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ↑√2 * (1 / 2) := by push_cast; ring
  have hh' : -((Real.sqrt 2 / 2 : ℝ) : ℂ) = ↑√2 * (-1 / 2) := by push_cast; ring
  have e00 : ↑√2 / 2 = (↑√2 : ℂ)⁻¹ := by rw [show (↑√2 / 2 : ℂ) = ↑(√2 / 2) by push_cast; ring, h2]
  have e01 : -(↑√2 / 2) = -(↑√2 : ℂ)⁻¹ := by rw [e00]
  have hc'' : Complex.cos (↑Real.pi * 7 / 4) = (↑√2 : ℂ)⁻¹ := by
    rw [show (↑Real.pi * 7 / 4 : ℂ) = ↑Real.pi * (7 / 4) by ring, hc', ← e00]; ring
  have hs'' : Complex.sin (↑Real.pi * 7 / 4) = -(↑√2 : ℂ)⁻¹ := by
    rw [show (↑Real.pi * 7 / 4 : ℂ) = ↑Real.pi * (7 / 4) by ring, hs', ← e00]; ring
  fin_cases c2 <;> fin_cases c1 <;> fin_cases b <;> simp only [kw_coin] <;> norm_num <;>
    first | exact e00 | exact hc'' | exact hs''

lemma kw_chi_shift (d : ℕ) [NeZero d] (k n : ZMod d) (c1 : Fin 2) :
    kw_chi d k (n + if c1 = 0 then 1 else -1) =
      kw_chi d k n * (if c1 = 0 then (Real.cos (kw_ang d k) : ℂ) + Complex.I * (Real.sin (kw_ang d k) : ℂ)
        else (Real.cos (kw_ang d k) : ℂ) - Complex.I * (Real.sin (kw_ang d k) : ℂ)) := by
  rw [kw_chi_add]
  congr 1
  split_ifs with h
  · rw [kw_chi_one, mul_comm, Complex.exp_mul_I]
    push_cast
    ring
  · rw [kw_chi_neg_one]
    rw [show -Complex.I * (kw_ang d k : ℂ) = ((-(kw_ang d k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

lemma kw_pair_sum (f : Fin 2 × Fin 2 → ℂ) : ∑ c, f c = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

lemma kw_eig (d : ℕ) [NeZero d] (p : ZMod d × Bool) (n : ZMod d) (c : Fin 2 × Fin 2) :
    kw_step d (fun m e => kw_chi d p.1 m * kw_w d p e) n c =
      kw_chi d p.1 n * kw_lam d p * kw_w d p c := by
  have hD : (kw_D d p.1 : ℂ) ≠ 0 := by exact_mod_cast (kw_D_pos d p.1).ne'
  have hD2 : (kw_D d p.1 : ℂ) ^ 2 = 2 - (Real.sin (kw_ang d p.1) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, kw_D_sq]; push_cast; ring
  have hs2 : (Real.sin (kw_ang d p.1) : ℂ) ^ 2 + (Real.cos (kw_ang d p.1) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq]; norm_num
  have hsq := kw_sqrt2_sq
  have hne := kw_sqrt2_ne
  unfold kw_step
  rw [Fin.sum_univ_two]
  simp only [kw_chi_shift]
  obtain ⟨k, σ⟩ := p
  obtain ⟨c1, c2⟩ := c
  have hsc : ∀ x : ℝ, Complex.sin (x : ℂ) = (Real.sin x : ℂ) := fun x => (Complex.ofReal_sin x).symm
  have hcc : ∀ x : ℝ, Complex.cos (x : ℂ) = (Real.cos x : ℂ) := fun x => (Complex.ofReal_cos x).symm
  fin_cases σ <;> fin_cases c1 <;> fin_cases c2 <;>
    simp only [kw_coin_vals, kw_w, kw_wp, kw_lam] <;> norm_num <;>
    simp only [hsc, hcc] <;>
    (try field_simp) <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf <;>
    (try rw [hD2]) <;> ring_nf <;>
    first
    | linear_combination (4 * kw_chi d k n) * hs2
    | linear_combination (-4 * kw_chi d k n) * hs2

noncomputable def kw_psi (d : ℕ) [NeZero d] (t : ℕ) (n : ZMod d) (c : Fin 2 × Fin 2) : ℂ :=
  (d : ℂ)⁻¹ * ∑ p : ZMod d × Bool, kw_chi d p.1 n * kw_lam d p ^ t * kw_w d p c

lemma kw_prod_sum (d : ℕ) [NeZero d] (f : ZMod d × Bool → ℂ) :
    ∑ p : ZMod d × Bool, f p = ∑ k : ZMod d, (f (k, true) + f (k, false)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

lemma kw_psi_zero (d : ℕ) [NeZero d] (n : ZMod d) (c : Fin 2 × Fin 2) :
    kw_psi d 0 n c = if n = 0 then 1 / 2 else 0 := by
  unfold kw_psi
  simp only [pow_zero, mul_one]
  rw [kw_prod_sum]
  have hw : ∀ k : ZMod d, kw_chi d k n * kw_w d (k, true) c + kw_chi d k n * kw_w d (k, false) c =
      kw_chi d k n * (1 / 2) := by
    intro k
    simp only [kw_w]
    norm_num
    ring
  simp_rw [hw]
  rw [← Finset.sum_mul, kw_chi_sum]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  split_ifs <;> field_simp; ring

lemma kw_psi_succ (d : ℕ) [NeZero d] (t : ℕ) :
    kw_step d (kw_psi d t) = kw_psi d (t + 1) := by
  funext n c
  have hlin : kw_step d (kw_psi d t) n c =
      (d : ℂ)⁻¹ * ∑ p : ZMod d × Bool, kw_lam d p ^ t *
        kw_step d (fun m e => kw_chi d p.1 m * kw_w d p e) n c := by
    unfold kw_step kw_psi
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hlin]
  unfold kw_psi
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [kw_eig]
  ring

lemma kw_iter (d : ℕ) [NeZero d] (t : ℕ) :
    (kw_step d)^[t] (fun n _ => if n = 0 then 1 / 2 else 0) = kw_psi d t := by
  induction t with
  | zero =>
    funext n c
    simp [kw_psi_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, kw_psi_succ]

lemma kw_lam_normSq (d : ℕ) (p : ZMod d × Bool) : Complex.normSq (kw_lam d p) = 1 := by
  have hs2 := Real.sin_sq_add_cos_sq (kw_ang d p.1)
  have hD2 := kw_D_sq d p.1
  unfold kw_lam
  rw [Complex.normSq_div]
  have h2 : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  rw [h2]
  have hnum : Complex.normSq ((((if p.2 then kw_D d p.1 else -kw_D d p.1) : ℝ) : ℂ) +
      Complex.I * (Real.sin (kw_ang d p.1) : ℝ)) = 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    split_ifs <;> nlinarith [hD2]
  rw [hnum]
  norm_num

lemma kw_norm_sum (d : ℕ) [NeZero d] (k : ZMod d) :
    ∑ c : Fin 2 × Fin 2, (Complex.normSq (kw_w d (k, true) c) +
      Complex.normSq (kw_w d (k, false) c)) = 1 := by
  have hD := kw_D_pos d k
  have hD2 := kw_D_sq d k
  have hs2 := Real.sin_sq_add_cos_sq (kw_ang d k)
  have hDc : (kw_D d k : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, kw_w, kw_wp]
  norm_num
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  field_simp
  ring_nf
  nlinarith [hD2, hs2, hD]

lemma kw_lam_re (d : ℕ) (k : ZMod d) (σ : Bool) :
    (kw_lam d (k, σ)).re = (if σ then kw_D d k else -kw_D d k) / Real.sqrt 2 := by
  unfold kw_lam
  rw [Complex.div_ofReal_re]
  simp

lemma kw_lam_im (d : ℕ) (k : ZMod d) (σ : Bool) :
    (kw_lam d (k, σ)).im = Real.sin (kw_ang d k) / Real.sqrt 2 := by
  unfold kw_lam
  rw [Complex.div_ofReal_im]
  simp [Complex.sin_ofReal_re]

lemma kw_distinct (d : ℕ) (hd : 2 ≤ d) (hodd : Odd d) [NeZero d] (p q : ZMod d × Bool)
    (h : kw_lam d p = kw_lam d q) : p = q := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨k, σ⟩ := p
  obtain ⟨k', σ'⟩ := q
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [kw_lam_re, kw_lam_re] at hre
  rw [kw_lam_im, kw_lam_im] at him
  have hσ : σ = σ' := by
    have hDk := kw_D_pos d k
    have hDk' := kw_D_pos d k'
    cases σ <;> cases σ' <;> simp at hre ⊢
    · exfalso
      have h1 : 0 < kw_D d k / Real.sqrt 2 := div_pos hDk hs2
      have h2 : 0 < kw_D d k' / Real.sqrt 2 := div_pos hDk' hs2
      linarith
    · exfalso
      have h1 : 0 < kw_D d k / Real.sqrt 2 := div_pos hDk hs2
      have h2 : 0 < kw_D d k' / Real.sqrt 2 := div_pos hDk' hs2
      linarith
  subst hσ
  have hsin : Real.sin (kw_ang d k) = Real.sin (kw_ang d k') := by
    exact (div_left_inj' hs2.ne').mp him
  rw [Real.sin_eq_sin_iff] at hsin
  obtain ⟨m, hm | hm⟩ := hsin
  · have hk : k = k' := by
      have hπ := Real.pi_pos
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      unfold kw_ang at hm
      have key : (k'.val : ℝ) = (m : ℝ) * d + k.val := by
        have h2 : (2 * Real.pi / d) * k'.val = (2 * Real.pi / d) * ((m : ℝ) * d + k.val) := by
          field_simp
          field_simp at hm
          linarith
        exact mul_left_cancel₀ (by positivity) h2
      have hkv : k'.val < d := ZMod.val_lt k'
      have hkv2 : k.val < d := ZMod.val_lt k
      have hm0 : m = 0 := by
        have h1 : (k'.val : ℝ) < d := by exact_mod_cast hkv
        have h2 : (0 : ℝ) ≤ k.val := by positivity
        have h3 : (0 : ℝ) ≤ k'.val := by positivity
        have h4 : (k.val : ℝ) < d := by exact_mod_cast hkv2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : m ≤ -1 := by omega
          have : (m : ℝ) ≤ -1 := by exact_mod_cast this
          nlinarith
        · have : 1 ≤ m := by omega
          have : (1 : ℝ) ≤ m := by exact_mod_cast this
          nlinarith
      subst hm0
      have : k'.val = k.val := by
        have : (k'.val : ℝ) = k.val := by rw [key]; ring
        exact_mod_cast this
      exact (ZMod.val_injective d this).symm
    rw [hk]
  · exfalso
    have hπ := Real.pi_pos
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    unfold kw_ang at hm
    have key : (k.val : ℝ) + k'.val = (2 * (m : ℝ) + 1) * d / 2 := by
      have h2 : (2 * Real.pi / d) * ((k.val : ℝ) + k'.val) = (2 * Real.pi / d) * ((2 * (m : ℝ) + 1) * d / 2) := by
        field_simp
        field_simp at hm
        linarith
      exact mul_left_cancel₀ (by positivity) h2
    have hkv : k.val < d := ZMod.val_lt k
    have hkv2 : k'.val < d := ZMod.val_lt k'
    have hsum : (k.val : ℝ) + k'.val < 2 * d := by
      have : (k.val : ℝ) < d := by exact_mod_cast hkv
      have : (k'.val : ℝ) < d := by exact_mod_cast hkv2
      linarith
    have hsum0 : (0 : ℝ) ≤ k.val + k'.val := by positivity
    have hmrange : m = 0 ∨ m = 1 := by
      by_contra hno
      push Not at hno
      rcases lt_or_ge m 0 with hlt | hge
      · have : m ≤ -1 := by omega
        have : (m : ℝ) ≤ -1 := by exact_mod_cast this
        nlinarith
      · have : 2 ≤ m := by omega
        have : (2 : ℝ) ≤ m := by exact_mod_cast this
        nlinarith
    obtain ⟨r, hr⟩ := hodd
    have hdodd : (d : ℝ) = 2 * r + 1 := by exact_mod_cast hr
    rcases hmrange with rfl | rfl
    · have : (2 : ℝ) * (k.val + k'.val) = d := by rw [key]; push_cast; ring
      have : 2 * (k.val + k'.val) = d := by exact_mod_cast this
      omega
    · have : (2 : ℝ) * (k.val + k'.val) = 3 * d := by rw [key]; push_cast; ring
      have : 2 * (k.val + k'.val) = 3 * d := by exact_mod_cast this
      omega

lemma kw_conj_chi (d : ℕ) [NeZero d] (k n : ZMod d) :
    (starRingEnd ℂ) (kw_chi d k n) * kw_chi d k n = 1 := by
  unfold kw_chi kw_om
  rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have : ((k * n).val : ℂ) * (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I / ↑d) +
      ((k * n).val : ℂ) * (2 * ↑Real.pi * Complex.I / ↑d) = 0 := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [this, Complex.exp_zero]

noncomputable def kw_coef (d : ℕ) [NeZero d] (n : ZMod d) (c : Fin 2 × Fin 2) (p : ZMod d × Bool) : ℂ :=
  (d : ℂ)⁻¹ * kw_chi d p.1 n * kw_w d p c

lemma kw_psi_coef (d : ℕ) [NeZero d] (t : ℕ) (n : ZMod d) (c : Fin 2 × Fin 2) :
    kw_psi d t n c = ∑ p : ZMod d × Bool, kw_coef d n c p * kw_lam d p ^ t := by
  unfold kw_psi kw_coef
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma kw_normSq_expand (d : ℕ) [NeZero d] (t : ℕ) (n : ZMod d) (c : Fin 2 × Fin 2) :
    ((Complex.normSq (kw_psi d t n c) : ℝ) : ℂ) =
      ∑ p : ZMod d × Bool, ∑ q : ZMod d × Bool,
        kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c q) *
          (kw_lam d p * (starRingEnd ℂ) (kw_lam d q)) ^ t := by
  rw [Complex.normSq_eq_conj_mul_self, kw_psi_coef, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [map_mul, map_pow]
  ring


lemma kw_diag_term (d : ℕ) [NeZero d] (n : ZMod d) (c : Fin 2 × Fin 2) (p : ZMod d × Bool) (t : ℕ) :
    kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c p) *
      (kw_lam d p * (starRingEnd ℂ) (kw_lam d p)) ^ t =
      ((d : ℂ) ^ 2)⁻¹ * (Complex.normSq (kw_w d p c) : ℂ) := by
  have h1 := kw_conj_chi d p.1 n
  have h2 : kw_lam d p * (starRingEnd ℂ) (kw_lam d p) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, kw_lam_normSq]
    norm_num
  have h3 : kw_w d p c * (starRingEnd ℂ) (kw_w d p c) = (Complex.normSq (kw_w d p c) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [h2, one_pow]
  unfold kw_coef
  simp only [map_mul, map_inv₀, map_natCast]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp
  linear_combination ((Complex.normSq (kw_w d p c) : ℂ)) * h1 +
    (kw_chi d p.1 n * (starRingEnd ℂ) (kw_chi d p.1 n)) * h3

lemma kw_diag_sum (d : ℕ) [NeZero d] (n : ZMod d) (t : ℕ) :
    ∑ c : Fin 2 × Fin 2, ∑ p : ZMod d × Bool,
      kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c p) *
        (kw_lam d p * (starRingEnd ℂ) (kw_lam d p)) ^ t = (1 / d : ℂ) := by
  simp_rw [kw_diag_term]
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [kw_prod_sum]
  have hns : ∀ k : ZMod d,
      (∑ c : Fin 2 × Fin 2, (Complex.normSq (kw_w d (k, true) c) : ℂ)) +
      (∑ c : Fin 2 × Fin 2, (Complex.normSq (kw_w d (k, false) c) : ℂ)) = 1 := by
    intro k
    rw [← Finset.sum_add_distrib]
    exact_mod_cast kw_norm_sum d k
  simp_rw [hns]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  field_simp

lemma kw_ratio_ne_one (d : ℕ) (hd : 2 ≤ d) (hodd : Odd d) [NeZero d]
    (p q : ZMod d × Bool) (hpq : p ≠ q) :
    kw_lam d p * (starRingEnd ℂ) (kw_lam d q) ≠ 1 := by
  intro h
  apply hpq
  apply kw_distinct d hd hodd
  have h2 : kw_lam d q * (starRingEnd ℂ) (kw_lam d q) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, kw_lam_normSq]
    norm_num
  have hq : kw_lam d q ≠ 0 := by
    intro h0
    rw [h0] at h2
    simp at h2
  have : kw_lam d p * (starRingEnd ℂ) (kw_lam d q) = kw_lam d q * (starRingEnd ℂ) (kw_lam d q) := by
    rw [h, h2]
  exact mul_right_cancel₀ (by intro hc; apply hq; exact (starRingEnd ℂ).injective (by simpa using hc)) this

lemma kw_cesaro_geom (z : ℂ) (hz : z ≠ 1) (hn : ‖z‖ = 1) :
    Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.range T, z ^ (t + 1)) / (T : ℂ))
      Filter.atTop (nhds 0) := by
  have hform : ∀ T : ℕ, (∑ t ∈ Finset.range T, z ^ (t + 1)) = z * (z ^ T - 1) / (z - 1) := by
    intro T
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hz]
    ring
  simp_rw [hform]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hden : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  refine squeeze_zero (fun T => norm_nonneg _) (fun T => ?_)
    (g := fun T : ℕ => (2 / ‖z - 1‖) / T) ?_
  · rw [norm_div, norm_div, norm_mul, hn, one_mul, Complex.norm_natCast]
    have hb : ‖z ^ T - 1‖ ≤ 2 := by
      calc ‖z ^ T - 1‖ ≤ ‖z ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hn, one_pow, norm_one]; norm_num
    gcongr
  · exact tendsto_const_div_atTop_nhds_zero_nat _

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd hodd
  have : NeZero d := ⟨by omega⟩
  dsimp only
  intro n
  have hstep : (fun (ψ : ZMod d → Fin 2 × Fin 2 → ℂ) (n : ZMod d) (c : Fin 2 × Fin 2) =>
      ∑ b : Fin 2,
        ((!![Real.cos (if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4),
            Real.sin (if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4);
            Real.sin (if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4),
            -Real.cos (if c.2 = 0 then Real.pi / 4 else Real.pi * (1 + 6) / 4)] :
            Matrix (Fin 2) (Fin 2) ℝ) c.1 b : ℂ) *
          ψ (n + if c.1 = 0 then 1 else -1) (c.2, b)) = kw_step d := rfl
  rw [hstep]
  have hiter : ∀ t, ((kw_step d)^[t]) (fun n _ => if n = 0 then 1 / 2 else 0) = kw_psi d t :=
    kw_iter d
  simp_rw [hiter]
  -- complex version of the average
  have hprob : ∀ t : ℕ, ((∑ c : Fin 2 × Fin 2, Complex.normSq (kw_psi d (t + 1) n c) : ℝ) : ℂ) =
      ∑ c : Fin 2 × Fin 2, ∑ p : ZMod d × Bool, ∑ q : ZMod d × Bool,
        (kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c q)) *
          (kw_lam d p * (starRingEnd ℂ) (kw_lam d q)) ^ (t + 1) := by
    intro t
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    rw [kw_normSq_expand]
  have havg : ∀ T : ℕ,
      (((∑ t ∈ Finset.range T, ∑ c : Fin 2 × Fin 2,
        Complex.normSq (kw_psi d (t + 1) n c)) / (T : ℝ) : ℝ) : ℂ) =
      ∑ c : Fin 2 × Fin 2, ∑ p : ZMod d × Bool, ∑ q : ZMod d × Bool,
        (kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c q)) *
          ((∑ t ∈ Finset.range T, (kw_lam d p * (starRingEnd ℂ) (kw_lam d q)) ^ (t + 1)) / (T : ℂ)) := by
    intro T
    rw [Complex.ofReal_div, Complex.ofReal_sum]
    simp_rw [hprob]
    simp_rw [Finset.sum_div, Finset.sum_comm (s := Finset.range T)]
    apply Finset.sum_congr rfl
    intro c _
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
    rw [Finset.sum_comm (s := Finset.range T)]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_div, ← Finset.mul_sum]
    simp only [div_eq_mul_inv]
    rw [mul_assoc, Finset.sum_mul]
    push_cast; rfl
  have hlim : Filter.Tendsto (fun T : ℕ =>
      (((∑ t ∈ Finset.range T, ∑ c : Fin 2 × Fin 2,
        Complex.normSq (kw_psi d (t + 1) n c)) / (T : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds (1 / d : ℂ)) := by
    simp_rw [havg]
    have hterm : ∀ (c : Fin 2 × Fin 2) (p q : ZMod d × Bool),
        Filter.Tendsto (fun T : ℕ =>
          (kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c q)) *
            ((∑ t ∈ Finset.range T, (kw_lam d p * (starRingEnd ℂ) (kw_lam d q)) ^ (t + 1)) / (T : ℂ)))
          Filter.atTop
          (nhds (if p = q then kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c p) else 0)) := by
      intro c p q
      by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left rfl]
        have hz : kw_lam d p * (starRingEnd ℂ) (kw_lam d p) = 1 := by
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, kw_lam_normSq]
          norm_num
        have hev : ∀ᶠ T : ℕ in Filter.atTop,
            (kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c p)) *
              ((∑ t ∈ Finset.range T, (kw_lam d p * (starRingEnd ℂ) (kw_lam d p)) ^ (t + 1)) / (T : ℂ)) =
            kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c p) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with T hT
          rw [hz]
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have : (T : ℂ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
          field_simp
        exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
      · rw [ite_eq_right hpq]
        have hz1 : kw_lam d p * (starRingEnd ℂ) (kw_lam d q) ≠ 1 :=
          kw_ratio_ne_one d hd hodd p q hpq
        have hzn : ‖kw_lam d p * (starRingEnd ℂ) (kw_lam d q)‖ = 1 := by
          rw [norm_mul, Complex.norm_conj]
          have hp : ‖kw_lam d p‖ = 1 := by
            rw [Complex.norm_def, kw_lam_normSq, Real.sqrt_one]
          have hq : ‖kw_lam d q‖ = 1 := by
            rw [Complex.norm_def, kw_lam_normSq, Real.sqrt_one]
          rw [hp, hq, mul_one]
        have := (kw_cesaro_geom _ hz1 hzn).const_mul
          (kw_coef d n c p * (starRingEnd ℂ) (kw_coef d n c q))
        simpa using this
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 2 × Fin 2)) (fun c _ =>
      tendsto_finsetSum (Finset.univ : Finset (ZMod d × Bool)) (fun p _ =>
        tendsto_finsetSum (Finset.univ : Finset (ZMod d × Bool)) (fun q _ => hterm c p q)))
    convert hsum using 1
    -- limit value
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := kw_diag_sum d n 0
    rw [one_div]
    simpa using this.symm
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  convert hre using 2
  simp
