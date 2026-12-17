module

public import CoulombCutoff.Short.S4Average.AssemblyDefs

/-!
# Assembly, clause 1: auxiliary bounds for the polynomial bound on `Q`

Helpers for `Qfixed_poly_bound` (node A.S4.23a; rev4 L739-746, "the same formulas give polynomial
bounds on `𝔇_N P` for velocities bounded by `N²`").  The only non-trivial terms of `Q` are
`𝔇_N w_k`, the derivatives of the weights along `(1, particleField Z)` (`Qfixed` writes
`𝔇_N(w_i w_j)` as `𝔇_N w_i · w_j + w_i · 𝔇_N w_j`); each is bounded by
`‖fderiv w_k‖ · ‖(1, particleField Z)‖` and the norm of the `fderiv` by a Lipschitz bound at the
base point (`norm_fderiv_le_of_lip'`, which also covers the non-differentiable case;
`DNop_weight_le`, `DNop_weight_poly`; the product versions `DNop_weightProd_*` are kept).
The Lipschitz constant must be uniform over the contexts fitting the data, so the characteristics
are controlled from `eq:bounds` only (`‖E_t‖ ≤ C`, `‖∇E_t‖ ≤ C` on `[-1, T+1]`) by Grönwall, with
the velocity of the base point (`≤ N²`) entering the time derivative.  The remaining terms are
bounded by the sup bounds `|K_ε| ≤ ε⁻²`, `|U| ≤ 8Ψε⁻²`, `primPB_bdd`, `gP_sup_bound_l`.
Differs from the paper: none (the paper states the polynomial bound without proof).

Main declarations: `char_shift_uniform`, `Hvisit_sub_le_uniform`, `DNop_weightProd_le`,
`DNop_weightProd_poly`, `DNop_weight_le`, `DNop_weight_poly`, `Dpair_poly_nat`, `primP_poly_nat`,
`abs_sum_pairs_le`.
-/

@[expose] public section

namespace CoulombCutoff

open Set

section FlowUniform

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}

/-- Speed bound for a characteristic on `[a, b]` with `‖E‖ ≤ C₀` there:
`|φ_{r,σ}(z) - φ_{r',σ}(z)| ≤ (|v| + C₀ (b - a) + C₀) |r - r'|` (mean value inequality, first for
the velocity, then for the phase point). -/
theorem char_speed_uniform (h : IsVlasovCharacteristic ω f φ) {a b C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE : ∀ s ∈ Icc a b, ∀ x, ‖selfField ω f s x‖ ≤ C₀) {σ r r' : ℝ}
    (hσ : σ ∈ Icc a b) (hr : r ∈ Icc a b) (hr' : r' ∈ Icc a b) (z : Phase) :
    dist (φ r σ z) (φ r' σ z) ≤ (‖z.2‖ + C₀ * (b - a) + C₀) * |r - r'| := by
  have hba : 0 ≤ b - a := by linarith [hσ.1, hσ.2]
  have hab : ∀ u ∈ Icc a b, |u - σ| ≤ b - a := fun u hu => by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hσ.1, hσ.2]
  have hv : ∀ u ∈ Icc a b, ‖(φ u σ z).2‖ ≤ ‖z.2‖ + C₀ * (b - a) := by
    intro u hu
    have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun r => (φ r σ z).2)
        (selfField ω f x (φ x σ z).1) (Icc a b) x := fun x _ => by
      have h0 := (hasFDerivAt_snd (𝕜 := ℝ) (p := φ x σ z)).comp_hasDerivAt x (h.deriv σ z x)
      have : HasDerivAt (fun r => (φ r σ z).2) (selfField ω f x (φ x σ z).1) x := by
        simpa [Function.comp_def] using h0
      exact this.hasDerivWithinAt
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun x hx => hE x hx _)
      (convex_Icc a b) hσ hu
    rw [h.self, Real.norm_eq_abs] at this
    have h2 : C₀ * |u - σ| ≤ C₀ * (b - a) := mul_le_mul_of_nonneg_left (hab u hu) hC₀
    calc ‖(φ u σ z).2‖ ≤ ‖(φ u σ z).2 - z.2‖ + ‖z.2‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun r => φ r σ z)
      ((φ x σ z).2, selfField ω f x (φ x σ z).1) (Icc a b) x := fun x _ =>
    (h.deriv σ z x).hasDerivWithinAt
  have hb : ∀ x ∈ Icc a b, ‖((φ x σ z).2, selfField ω f x (φ x σ z).1)‖ ≤
      ‖z.2‖ + C₀ * (b - a) + C₀ := by
    intro x hx
    have h1 := hE x hx (φ x σ z).1
    have h2 := mul_nonneg hC₀ hba
    have h3 := norm_nonneg z.2
    have h4 := hv x hx
    rw [Prod.norm_def]
    exact max_le (by linarith) (by simp only; linarith)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc a b) hr' hr
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact this

/-- Grönwall bound for two characteristics on `[a, b]`, uniform in the data: with `‖E‖ ≤ C₀` and
`E_s` `K`-Lipschitz on `[a, b]`,
`|φ_{r,s}(w) - φ_{r,s'}(z)| ≤ e^{max(1,K)(b-a)} (|w - z| + (|v| + C₀(b-a) + C₀)|s - s'|)`. -/
theorem char_dist_uniform (h : IsVlasovCharacteristic ω f φ) {a b C₀ : ℝ} {K : NNReal}
    (hC₀ : 0 ≤ C₀) (hE : ∀ s ∈ Icc a b, ∀ x, ‖selfField ω f s x‖ ≤ C₀)
    (hL : ∀ s ∈ Icc a b, LipschitzWith K (selfField ω f s)) {r s s' : ℝ}
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (w z : Phase) :
    dist (φ r s w) (φ r s' z) ≤ Real.exp (max 1 (K : ℝ) * (b - a)) *
      (dist w z + (‖z.2‖ + C₀ * (b - a) + C₀) * |s - s'|) := by
  have hba : 0 ≤ b - a := by linarith [hs.1, hs.2]
  have hF : ∀ t ∈ Icc a b, LipschitzOnWith (max 1 K) (vlasovField (selfField ω f) t) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ => ?_
    have h1 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist (selfField ω f t z.1) (selfField ω f t z'.1) ≤ K * dist z z' :=
      ((hL t ht).dist_le_mul _ _).trans (by gcongr; rw [Prod.dist_eq]; exact le_max_left _ _)
    have hm : (1 : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_left _ _
    have hK : (K : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_right _ _
    rw [vlasovField, vlasovField, Prod.dist_eq]
    refine max_le ?_ ?_
    · simp only; nlinarith [dist_nonneg (x := z) (y := z')]
    · simp only; nlinarith [dist_nonneg (x := z) (y := z')]
  have key := dist_le_of_solutions_Icc (F := vlasovField (selfField ω f)) (S := univ)
    (K := max 1 K) (c := a) (d := b) hF (f := fun r => φ r s w) (g := fun r => φ r s' z)
    (fun r _ => h.deriv s w r) (fun r _ => mem_univ _)
    (fun r _ => h.deriv s' z r) (fun r _ => mem_univ _) hs hr
  simp only [h.self, NNReal.coe_max, NNReal.coe_one] at key
  have hsp := char_speed_uniform h hC₀ hE hs' hs' hs z
  rw [h.self] at hsp
  have hE1 : Real.exp (max 1 (K : ℝ) * |r - s|) ≤ Real.exp (max 1 (K : ℝ) * (b - a)) := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs.1, hs.2]
  have hd : dist w (φ s s' z) ≤ dist w z + (‖z.2‖ + C₀ * (b - a) + C₀) * |s - s'| := by
    calc dist w (φ s s' z) ≤ dist w z + dist z (φ s s' z) := dist_triangle _ _ _
      _ ≤ _ := by rw [abs_sub_comm]; linarith
  calc dist (φ r s w) (φ r s' z) ≤ dist w (φ s s' z) * Real.exp (max 1 (K : ℝ) * |r - s|) := key
    _ ≤ (dist w z + (‖z.2‖ + C₀ * (b - a) + C₀) * |s - s'|) *
        Real.exp (max 1 (K : ℝ) * (b - a)) :=
        mul_le_mul hd hE1 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Joint bound for the shifted characteristics `z_σ` of `Iint`: with `B = |v| + C₀(b-a) + C₀`
and `E = e^{max(1,K)(b-a)}`,
`|φ_{t'+σ,t'}(w) - φ_{t+σ,t}(z)| ≤ (E(1+B) + B)(|w - z| + |t' - t|)`. -/
theorem char_shift_uniform (h : IsVlasovCharacteristic ω f φ) {a b C₀ : ℝ} {K : NNReal}
    (hC₀ : 0 ≤ C₀) (hE : ∀ s ∈ Icc a b, ∀ x, ‖selfField ω f s x‖ ≤ C₀)
    (hL : ∀ s ∈ Icc a b, LipschitzWith K (selfField ω f s)) {t t' σ : ℝ}
    (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (htσ : t + σ ∈ Icc a b) (ht'σ : t' + σ ∈ Icc a b)
    (w z : Phase) :
    dist (φ (t' + σ) t' w) (φ (t + σ) t z) ≤
      (Real.exp (max 1 (K : ℝ) * (b - a)) * (1 + (‖z.2‖ + C₀ * (b - a) + C₀)) +
        (‖z.2‖ + C₀ * (b - a) + C₀)) * (dist w z + |t' - t|) := by
  have hba : 0 ≤ b - a := by linarith [ht.1, ht.2]
  have d1 := char_dist_uniform h hC₀ hE hL ht'σ ht' ht w z
  have d2 := char_speed_uniform h hC₀ hE ht ht'σ htσ z
  rw [show t' + σ - (t + σ) = t' - t by ring] at d2
  set E := Real.exp (max 1 (K : ℝ) * (b - a))
  set B := ‖z.2‖ + C₀ * (b - a) + C₀
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hB0 : 0 ≤ B := by have := norm_nonneg z.2; have := mul_nonneg hC₀ hba; positivity
  have hd0 := dist_nonneg (x := w) (y := z)
  have hx0 := abs_nonneg (t' - t)
  calc dist (φ (t' + σ) t' w) (φ (t + σ) t z)
      ≤ dist (φ (t' + σ) t' w) (φ (t' + σ) t z) + dist (φ (t' + σ) t z) (φ (t + σ) t z) :=
        dist_triangle _ _ _
    _ ≤ E * (dist w z + B * |t' - t|) + B * |t' - t| := add_le_add d1 d2
    _ ≤ _ := by nlinarith [mul_nonneg hE0 hB0, mul_nonneg (mul_nonneg hE0 hB0) hd0,
        mul_nonneg hE0 hx0, mul_nonneg hB0 hd0]

end FlowUniform

/-- `I` is controlled by the distance of the paths: if the paths through `w, w'` at time `t'`
stay within `D, D'` of those through `z, z'` at time `t` on the window, then
`|I(t', w, w') - I(t, z, z')| ≤ 2 τ log²N · 3 r₀⁻² (D + D')` (`kernel_r0_lip`). -/
theorem Iint_sub_le_of_path {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {t t' : ℝ}
    {w w' z z' : Phase} {D D' : ℝ}
    (hd : ∀ σ ∈ Icc (-(tauScale N * Real.log N ^ 2)) (tauScale N * Real.log N ^ 2),
      dist (c.pathAt t' σ w) (c.pathAt t σ z) ≤ D)
    (hd' : ∀ σ ∈ Icc (-(tauScale N * Real.log N ^ 2)) (tauScale N * Real.log N ^ 2),
      dist (c.pathAt t' σ w') (c.pathAt t σ z') ≤ D') :
    |c.Iint N t' w w' - c.Iint N t z z'| ≤
      2 * (tauScale N * Real.log N ^ 2) * (3 / r0Scale N ^ 2) * (D + D') := by
  have hτ := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  set W : ℝ := tauScale N * Real.log N ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set Fn : ℝ → Phase → Phase → ℝ → ℝ := fun t' w w' σ =>
    Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t' σ w w'‖ ^ 2) ^ (3 / 2 : ℝ) with hFn
  have hcont : ∀ (t' : ℝ) (w w' : Phase), Continuous (fun σ => Fn t' w w' σ) := by
    intro t' w w'
    have hj := AvgCtx.continuous_pathAt_joint hω hcω adm t'
    have hp1 : Continuous (fun σ : ℝ => c.pathAt t' σ w) :=
      hj.comp (continuous_id.prodMk continuous_const)
    have hp2 : Continuous (fun σ : ℝ => c.pathAt t' σ w') :=
      hj.comp (continuous_id.prodMk continuous_const)
    have h1 : Continuous (fun σ : ℝ => ‖c.relPos t' σ w w'‖) :=
      ((continuous_fst.comp hp1).sub (continuous_fst.comp hp2)).norm
    have h2 : Continuous (fun σ : ℝ =>
        (r0Scale N ^ 2 + ‖c.relPos t' σ w w'‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      (continuous_const.add (h1.pow 2)).rpow_const (fun q => Or.inr (by norm_num))
    have h3 : Continuous (fun σ : ℝ => Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2) :=
      (Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)).mul continuous_const
    exact h3.div h2 (fun q => by positivity)
  have hI : ∀ (t' : ℝ) (w w' : Phase), c.Iint N t' w w' = ∫ σ in (-W)..W, Fn t' w w' σ :=
    fun _ _ _ => rfl
  rw [hI, hI, ← intervalIntegral.integral_sub
    ((hcont _ _ _).intervalIntegrable _ _) ((hcont _ _ _).intervalIntegrable _ _)]
  have hbd : ∀ σ ∈ Set.uIoc (-W) W, ‖Fn t' w w' σ - Fn t z z' σ‖ ≤
      3 / r0Scale N ^ 2 * (D + D') := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hσ' : σ ∈ Icc (-W) W := ⟨hσ.1.le, hσ.2⟩
    have d1 := hd σ hσ'
    have d2 := hd' σ hσ'
    have hnorm : |‖c.relPos t' σ w w'‖ - ‖c.relPos t σ z z'‖| ≤ D + D' := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : c.relPos t' σ w w' - c.relPos t σ z z' =
          ((c.pathAt t' σ w).1 - (c.pathAt t σ z).1) -
            ((c.pathAt t' σ w').1 - (c.pathAt t σ z').1) := by
        unfold AvgCtx.relPos; abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖(c.pathAt t' σ w).1 - (c.pathAt t σ z).1‖
            = ‖(c.pathAt t' σ w - c.pathAt t σ z).1‖ := rfl
          _ ≤ ‖c.pathAt t' σ w - c.pathAt t σ z‖ := norm_fst_le _
          _ ≤ _ := by rw [← dist_eq_norm]; exact d1
      · calc ‖(c.pathAt t' σ w').1 - (c.pathAt t σ z').1‖
            = ‖(c.pathAt t' σ w' - c.pathAt t σ z').1‖ := rfl
          _ ≤ ‖c.pathAt t' σ w' - c.pathAt t σ z'‖ := norm_fst_le _
          _ ≤ _ := by rw [← dist_eq_norm]; exact d2
    have hex : Real.exp (-|σ| / tauScale N) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg σ]) hτ.le
    have hex0 := Real.exp_pos (-|σ| / tauScale N)
    have e : Fn t' w w' σ - Fn t z z' σ = Real.exp (-|σ| / tauScale N) *
        (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t' σ w w'‖ ^ 2) ^ (3 / 2 : ℝ) -
          r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ z z'‖ ^ 2) ^ (3 / 2 : ℝ)) := by
      simp only [hFn]; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hex0]
    have hk := kernel_r0_lip hr0 ‖c.relPos t' σ w w'‖ ‖c.relPos t σ z z'‖
    have hk' : 0 ≤ 3 / r0Scale N ^ 2 := by positivity
    calc Real.exp (-|σ| / tauScale N) * |_| ≤ 1 * (3 / r0Scale N ^ 2 *
          |‖c.relPos t' σ w w'‖ - ‖c.relPos t σ z z'‖|) :=
          mul_le_mul hex hk (abs_nonneg _) zero_le_one
      _ ≤ 3 / r0Scale N ^ 2 * (D + D') := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hnorm hk'
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [show |W - -W| = 2 * W by rw [abs_of_nonneg (by linarith)]; ring]
  ring

/-- The second term of `H` is globally Lipschitz in the distance:
`|(1 + u²/m²)^{-2} - (1 + v²/m²)^{-2}| ≤ (2/m)|u - v|` for `u, v ≥ 0`. -/
theorem second_term_lip {m : ℝ} (hm : 0 < m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(1 + u ^ 2 / m ^ 2) ^ (-2 : ℝ) - (1 + v ^ 2 / m ^ 2) ^ (-2 : ℝ)| ≤ 2 / m * |u - v| := by
  have h1 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-2 : ℝ) = ((1 + x) ^ 2)⁻¹ := by
    intro x hx; rw [Real.rpow_neg (by linarith), Real.rpow_two]
  rw [h1 _ (by positivity), h1 _ (by positivity)]
  set A := u / m with hA
  set B := v / m with hB
  have eA : u ^ 2 / m ^ 2 = A ^ 2 := by rw [hA, div_pow]
  have eB : v ^ 2 / m ^ 2 = B ^ 2 := by rw [hB, div_pow]
  have hA0 : 0 ≤ A := div_nonneg hu hm.le
  have hB0 : 0 ≤ B := div_nonneg hv hm.le
  have huv : 2 / m * |u - v| = 2 * |A - B| := by
    rw [hA, hB, ← sub_div, abs_div, abs_of_pos hm]; ring
  rw [eA, eB, huv]
  have hpA : 0 < (1 + A ^ 2) ^ 2 := by positivity
  have hpB : 0 < (1 + B ^ 2) ^ 2 := by positivity
  rw [inv_sub_inv hpA.ne' hpB.ne', abs_div, abs_of_pos (mul_pos hpA hpB),
    div_le_iff₀ (mul_pos hpA hpB)]
  have e : (1 + B ^ 2) ^ 2 - (1 + A ^ 2) ^ 2 = (B - A) * ((A + B) * (2 + A ^ 2 + B ^ 2)) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (A + B) * (2 + A ^ 2 + B ^ 2)), abs_sub_comm]
  have k1 : 2 + A ^ 2 + B ^ 2 ≤ 2 * ((1 + A ^ 2) * (1 + B ^ 2)) := by nlinarith [sq_nonneg (A * B)]
  have k2 : 2 * A ≤ 1 + A ^ 2 := by nlinarith [sq_nonneg (A - 1)]
  have k3 : 2 * B ≤ 1 + B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
  have kA : A * (2 + A ^ 2 + B ^ 2) ≤ (1 + A ^ 2) ^ 2 * (1 + B ^ 2) ^ 2 := by
    have s1 : A * (2 + A ^ 2 + B ^ 2) ≤ A * (2 * ((1 + A ^ 2) * (1 + B ^ 2))) :=
      mul_le_mul_of_nonneg_left k1 hA0
    have s2 : A * (2 * ((1 + A ^ 2) * (1 + B ^ 2))) ≤
        (1 + A ^ 2) * ((1 + A ^ 2) * (1 + B ^ 2)) := by
      have := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ (1 + A ^ 2) * (1 + B ^ 2))
      linarith
    have s3 : (1 + A ^ 2) * ((1 + A ^ 2) * (1 + B ^ 2)) ≤ (1 + A ^ 2) ^ 2 * (1 + B ^ 2) ^ 2 := by
      have : (1 + B ^ 2) ≤ (1 + B ^ 2) ^ 2 := by nlinarith [sq_nonneg B]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (1 + A ^ 2) ^ 2)
      nlinarith
    linarith
  have kB : B * (2 + A ^ 2 + B ^ 2) ≤ (1 + A ^ 2) ^ 2 * (1 + B ^ 2) ^ 2 := by
    have s1 : B * (2 + A ^ 2 + B ^ 2) ≤ B * (2 * ((1 + A ^ 2) * (1 + B ^ 2))) :=
      mul_le_mul_of_nonneg_left k1 hB0
    have s2 : B * (2 * ((1 + A ^ 2) * (1 + B ^ 2))) ≤
        (1 + B ^ 2) * ((1 + A ^ 2) * (1 + B ^ 2)) := by
      have := mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ (1 + A ^ 2) * (1 + B ^ 2))
      linarith
    have s3 : (1 + B ^ 2) * ((1 + A ^ 2) * (1 + B ^ 2)) ≤ (1 + A ^ 2) ^ 2 * (1 + B ^ 2) ^ 2 := by
      have : (1 + A ^ 2) ≤ (1 + A ^ 2) ^ 2 := by nlinarith [sq_nonneg A]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (1 + B ^ 2) ^ 2)
      nlinarith
    linarith
  have hk : (A + B) * (2 + A ^ 2 + B ^ 2) ≤ 2 * ((1 + A ^ 2) ^ 2 * (1 + B ^ 2) ^ 2) := by
    nlinarith
  have := mul_le_mul_of_nonneg_left hk (abs_nonneg (A - B))
  nlinarith

/-- **Uniform Lipschitz bound for `H` at a base point** with velocities `≤ V`: for `t ∈ [0,T]`,
`|t' - t| ≤ 1/2` and `τ log²N ≤ 1/2`,
`|H(t', w, w') - H(t, z, z')| ≤ L_H (|w - z| + |w' - z'| + 2|t' - t|)` with
`L_H = 2 τ log²N · 3 r₀⁻² (E(1+B) + B) + 2/m`, `E = e^{max(1,|C|)(T+2)}`, `B = V + |C|(T+2) + |C|`;
the constant depends on the context only through the data bounds `C, T` (`eq:bounds`). -/
theorem Hvisit_sub_le_uniform {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    (hW : tauScale N * Real.log N ^ 2 ≤ 1 / 2) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (htt : |t' - t| ≤ 1 / 2) {V : ℝ} {w w' z z' : Phase} (hz : ‖z.2‖ ≤ V) (hz' : ‖z'.2‖ ≤ V) :
    |c.Hvisit N t' w w' - c.Hvisit N t z z'| ≤
      (2 * (tauScale N * Real.log N ^ 2) * (3 / r0Scale N ^ 2) *
        (Real.exp (max 1 |C| * (T + 2)) * (1 + (V + |C| * (T + 2) + |C|)) +
          (V + |C| * (T + 2) + |C|)) + 2 / mScale N) * (dist w z + dist w' z' + 2 * |t' - t|) := by
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hτ := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  have hm := mScale_pos hN
  set W : ℝ := tauScale N * Real.log N ^ 2 with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hE : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField c.ω c.f s x‖ ≤ |C| := fun s hs x =>
    ((adm.bounds s hs).field_le x).trans (le_abs_self C)
  have hL : ∀ s ∈ Icc (-1 : ℝ) (T + 1),
      LipschitzWith (Real.toNNReal |C|) (selfField c.ω c.f s) := fun s hs =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg C)]
      exact field_lipschitz_of_vpBounds (adm.bounds s hs) x y
  set E := Real.exp (max 1 |C| * (T + 2)) with hEdef
  set B := V + |C| * (T + 2) + |C| with hBdef
  set Λ := E * (1 + B) + B with hΛ
  have hV0 : 0 ≤ V := (norm_nonneg _).trans hz
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hB0 : 0 ≤ B := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  have hpath : ∀ (y y' : Phase), ‖y'.2‖ ≤ V → ∀ σ ∈ Icc (-W) W,
      dist (c.pathAt t' σ y) (c.pathAt t σ y') ≤ Λ * (dist y y' + |t' - t|) := by
    intro y y' hy' σ hσ
    obtain ⟨h1, h2⟩ := abs_le.1 htt
    have hmem : ∀ u, |u - t| ≤ 1 / 2 → u ∈ Icc (-1 : ℝ) (T + 1) := fun u hu => by
      obtain ⟨h3, h4⟩ := abs_le.1 hu; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem' : ∀ u, |u - t| ≤ 1 / 2 → u + σ ∈ Icc (-1 : ℝ) (T + 1) := fun u hu => by
      obtain ⟨h3, h4⟩ := abs_le.1 hu
      exact ⟨by linarith [ht.1, hσ.1, hW], by linarith [ht.2, hσ.2, hW]⟩
    have h0 : |t - t| ≤ 1 / 2 := by simp
    have key := char_shift_uniform adm.char (abs_nonneg C) hE hL (hmem t h0) (hmem t' htt)
      (hmem' t h0) (hmem' t' htt) y y'
    rw [show T + 1 - -1 = T + 2 by ring, Real.coe_toNNReal _ (abs_nonneg C)] at key
    unfold AvgCtx.pathAt
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hb : ‖y'.2‖ + |C| * (T + 2) + |C| ≤ B := by rw [hBdef]; linarith
    have := mul_le_mul_of_nonneg_left
      (show 1 + (‖y'.2‖ + |C| * (T + 2) + |C|) ≤ 1 + B by linarith) hE0
    rw [hΛ]; linarith
  have hI := Iint_sub_le_of_path hω hcω adm hN (hpath w z hz) (hpath w' z' hz')
  rw [← hWdef] at hI
  unfold AvgCtx.Hvisit
  set a := c.Iint N t' w w'
  set b := c.Iint N t z z'
  have hI1 : 0 ≤ a := c.Iint_nonneg N t' w w'
  have hI2 : 0 ≤ b := c.Iint_nonneg N t z z'
  have p1 : |a / (1 + a) - b / (1 + b)| ≤ |a - b| := by
    have : a / (1 + a) - b / (1 + b) = (a - b) / ((1 + a) * (1 + b)) := by field_simp; ring
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b)),
      div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (a - b), mul_nonneg hI1 hI2]
  have huv : |‖w.1 - w'.1‖ - ‖z.1 - z'.1‖| ≤ dist w z + dist w' z' := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : w.1 - w'.1 - (z.1 - z'.1) = (w - z).1 - (w' - z').1 := by simp; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_fst_le _).trans (by rw [← dist_eq_norm])
    · exact (norm_fst_le _).trans (by rw [← dist_eq_norm])
  have p2 := second_term_lip hm (norm_nonneg (w.1 - w'.1)) (norm_nonneg (z.1 - z'.1))
  have hsum : |a / (1 + a) + (1 + ‖w.1 - w'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
      (b / (1 + b) + (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ))| ≤
      |a / (1 + a) - b / (1 + b)| + |(1 + ‖w.1 - w'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
        (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)| := by
    have := abs_add_le (a / (1 + a) - b / (1 + b))
      ((1 + ‖w.1 - w'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) -
        (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ))
    convert this using 2; ring
  refine hsum.trans ?_
  have hD1 := dist_nonneg (x := w) (y := z)
  have hD2 := dist_nonneg (x := w') (y := z')
  have hs0 := abs_nonneg (t' - t)
  have hc1 : 0 ≤ 2 * W * (3 / r0Scale N ^ 2) := by positivity
  have hc2 : 0 ≤ 2 / mScale N := by positivity
  have q1 : |a - b| ≤ 2 * W * (3 / r0Scale N ^ 2) * Λ * (dist w z + dist w' z' + 2 * |t' - t|) := by
    refine hI.trans (le_of_eq ?_); ring
  have q2 : 2 / mScale N * |‖w.1 - w'.1‖ - ‖z.1 - z'.1‖| ≤
      2 / mScale N * (dist w z + dist w' z' + 2 * |t' - t|) :=
    mul_le_mul_of_nonneg_left (by linarith) hc2
  have := p1.trans q1
  nlinarith

/-- From a Lipschitz bound for `H` at the base point `(t, Z)` to one for the weight:
`|w_i(t', Z') - w_i(t, Z)| ≤ M_χ N L_H · 4δ` when `|t' - t|, |Z'_k - Z_k| ≤ δ` (`D₀ ≥ 1`). -/
theorem weight_sub_le_of_H {c : AvgCtx} {χ : ℝ → ℝ} (hcχ : c.χ = χ) {Mχ : ℝ} (hM0 : 0 ≤ Mχ)
    (hM : ∀ a b, |χ a - χ b| ≤ Mχ * |a - b|) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} {Z : Config N}
    {LH : ℝ} (hLH : 0 ≤ LH)
    (hH : ∀ t' : ℝ, |t' - t| ≤ 1 / 2 → ∀ (w w' : Phase) (k l : Fin N),
      |c.Hvisit N t' w w' - c.Hvisit N t (Z k) (Z l)| ≤
        LH * (dist w (Z k) + dist w' (Z l) + 2 * |t' - t|))
    {t' : ℝ} (ht' : |t' - t| ≤ 1 / 2) {Z' : Config N} {δ : ℝ} (hδt : |t' - t| ≤ δ)
    (hδZ : ∀ k, dist (Z' k) (Z k) ≤ δ) (i : Fin N) :
    |c.weight N t' Z' i - c.weight N t Z i| ≤ Mχ * (N * (LH * (4 * δ))) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδt
  have hD1 : 1 ≤ D0Scale N := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hD0 : 0 < D0Scale N := by linarith
  have hrow : |c.rowH N t' Z' i - c.rowH N t Z i| ≤ N * (LH * (4 * δ)) := by
    unfold AvgCtx.rowH
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.univ.erase i,
        |c.Hvisit N t' (Z' i) (Z' k) - c.Hvisit N t (Z i) (Z k)| ≤ LH * (4 * δ) := by
      intro k _
      refine (hH t' ht' (Z' i) (Z' k) i k).trans ?_
      have := hδZ i; have := hδZ k
      exact mul_le_mul_of_nonneg_left (by linarith) hLH
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le _ _
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  unfold AvgCtx.weight
  rw [hcχ]
  refine (hM _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD0)]
  have hinv : (D0Scale N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
  have : (D0Scale N)⁻¹ * |c.rowH N t' Z' i - c.rowH N t Z i| ≤ N * (LH * (4 * δ)) :=
    (mul_le_mul hinv hrow (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  exact mul_le_mul_of_nonneg_left this hM0

/-- **Bound on `𝔇_N(w_i w_j)`** from a Lipschitz bound for `H` at the base point:
`|𝔇_N(w_i w_j)| ≤ 8 M_χ N L_H ‖(1, particleField Z)‖` (`norm_fderiv_le_of_lip'`, which also covers
the non-differentiable case, where the `fderiv` is `0`). -/
theorem DNop_weightProd_le {c : AvgCtx} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (hcχ : c.χ = χ)
    {Mχ : ℝ} (hM0 : 0 ≤ Mχ) (hM : ∀ a b, |χ a - χ b| ≤ Mχ * |a - b|) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} {Z : Config N} {LH : ℝ} (hLH : 0 ≤ LH)
    (hH : ∀ t' : ℝ, |t' - t| ≤ 1 / 2 → ∀ (w w' : Phase) (k l : Fin N),
      |c.Hvisit N t' w w' - c.Hvisit N t (Z k) (Z l)| ≤
        LH * (dist w (Z k) + dist w' (Z l) + 2 * |t' - t|)) (i j : Fin N) :
    |DNop c.ω (fun s Y => c.weight N s Y i * c.weight N s Y j) t Z| ≤
      8 * Mχ * N * LH * ‖((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)‖ := by
  have hχ' : IsCutoffProfile c.χ := hcχ ▸ hχ
  unfold DNop
  set P : ℝ × Config N → ℝ := fun q => c.weight N q.1 q.2 i * c.weight N q.1 q.2 j with hP
  have hfd : ‖fderiv ℝ P (t, Z)‖ ≤ 8 * Mχ * N * LH := by
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds (t, Z) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    set δ := ‖q - (t, Z)‖ with hδ
    have h1 : |q.1 - t| ≤ δ := by
      have := norm_fst_le (q - (t, Z)); simpa [Real.norm_eq_abs] using this
    have h2 : ∀ k, dist (q.2 k) (Z k) ≤ δ := fun k => by
      rw [dist_eq_norm]
      have e : q.2 k - Z k = (q - (t, Z)).2 k := rfl
      rw [e]
      exact (norm_le_pi_norm _ k).trans (norm_snd_le _)
    have ht' : |q.1 - t| ≤ 1 / 2 := by linarith
    have hwi := weight_sub_le_of_H hcχ hM0 hM hN hLH hH ht' h1 h2 i
    have hwj := weight_sub_le_of_H hcχ hM0 hM hN hLH hH ht' h1 h2 j
    obtain ⟨a0, a1⟩ := weight_mem_Icc hχ' N q.1 q.2 i
    obtain ⟨b0, b1⟩ := weight_mem_Icc hχ' N t Z j
    simp only [hP, Real.norm_eq_abs]
    set a' := c.weight N q.1 q.2 i
    set a := c.weight N t Z i
    set b' := c.weight N q.1 q.2 j
    set b := c.weight N t Z j
    have e : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
    rw [e]
    have k1 : |a' * (b' - b)| ≤ |b' - b| := by
      rw [abs_mul, abs_of_nonneg a0]; exact mul_le_of_le_one_left (abs_nonneg _) a1
    have k2 : |(a' - a) * b| ≤ |a' - a| := by
      rw [abs_mul, abs_of_nonneg b0]; exact mul_le_of_le_one_right (abs_nonneg _) b1
    calc |a' * (b' - b) + (a' - a) * b| ≤ |a' * (b' - b)| + |(a' - a) * b| := abs_add_le _ _
      _ ≤ Mχ * (N * (LH * (4 * δ))) + Mχ * (N * (LH * (4 * δ))) := by linarith
      _ = 8 * Mχ * N * LH * δ := by ring
  have := (fderiv ℝ P (t, Z)).le_opNorm
    ((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))

/-- The window of `I` is eventually short: `τ log²N ≤ 1/2` for large `N`. -/
theorem window_eventually_le_half :
    ∃ NW : ℕ, ∀ N : ℕ, NW ≤ N → tauScale N * Real.log N ^ 2 ≤ 1 / 2 := by
  have hX : Filter.Tendsto (fun N : ℕ => Real.log N ^ (2 : ℝ) * tauScale N) Filter.atTop
      (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 2 / 15)
      (by norm_num)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp, tauScale, div_eq_mul_inv]
    rw [← Real.rpow_neg h0.le]
  obtain ⟨NX, hNX⟩ := Filter.eventually_atTop.1
    (hX.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨NX, fun N hN => ?_⟩
  have := hNX N hN
  rw [Real.rpow_two] at this
  linarith [mul_comm (tauScale N) (Real.log N ^ 2)]

/-- `ε⁻² ≤ N²`. -/
theorem inv_shortCutoff_sq_le {N : ℕ} (hN : 1 ≤ N) : 1 / shortCutoff N ^ 2 ≤ (N : ℝ) ^ 2 := by
  have h := shortCutoff_inv_le hN
  have hε := shortCutoff_pos hN
  rw [one_div, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- `r₀⁻² ≤ N` (`N τ r₀² = 1`, `τ ≤ 1`). -/
theorem inv_r0Scale_sq_le {N : ℕ} (hN : 1 ≤ N) : 1 / r0Scale N ^ 2 ≤ N := by
  have h := (averaging_exponent_inequalities.2.2.2.1 N hN).1
  have hr := r0Scale_pos hN
  have hτ1 := tauScale_le_one hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hτ1 (by positivity : (0 : ℝ) ≤ N * r0Scale N ^ 2)]

/-- `m⁻¹ ≤ N` (`N m³ = 1`, `m ≤ 1`). -/
theorem inv_mScale_le {N : ℕ} (hN : 1 ≤ N) : 1 / mScale N ≤ N := by
  have h := (averaging_exponent_inequalities.2.2.2.1 N hN).2
  have hm := mScale_pos hN
  have hm1 : mScale N ≤ 1 := (mScale_le_tauScale hN).trans (tauScale_le_one hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hm]
  have : mScale N ^ 3 ≤ mScale N := by
    have : mScale N ^ 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hN0.le]

/-- `M = (N ε²)⁻¹ ≤ N`. -/
theorem Mscale_le_nat {N : ℕ} (hN : 1 ≤ N) : Mscale N ≤ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε := shortCutoff_pos hN
  have h := inv_shortCutoff_sq_le hN
  unfold Mscale
  rw [mul_inv, show (shortCutoff N ^ 2)⁻¹ = 1 / shortCutoff N ^ 2 from (one_div _).symm]
  calc (N : ℝ)⁻¹ * (1 / shortCutoff N ^ 2) ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = N := by field_simp

/-- `‖(1, particleField Z)‖ ≤ N²` when all velocities are `≤ N²` (`|K_ε| ≤ ε⁻² ≤ N²`). -/
theorem norm_one_particleField_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (hZ : ∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) :
    ‖((1 : ℝ), particleField (maxCutoffKernel ω (shortCutoff N)) Z)‖ ≤ (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hε := shortCutoff_pos hN
  have hK := inv_shortCutoff_sq_le hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  rw [Prod.norm_def]
  refine max_le (by simpa using hN2) ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  unfold particleField
  rw [Prod.norm_def]
  refine max_le (hZ i) ?_
  unfold particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hs : ‖∑ j ∈ Finset.univ.erase i, maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖ ≤
      N * (1 / shortCutoff N ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => maxCutoffKernel_norm_le hω hε _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le _ _
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * (N * (1 / shortCutoff N ^ 2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 / shortCutoff N ^ 2 := by field_simp
    _ ≤ _ := hK

/-- `|ΔF_i| ≤ ε⁻² + C₀` when `‖E_t‖ ≤ C₀` (`|K_ε| ≤ ε⁻²`; the version of
`forceDefect_norm_le` (S5) needed here, for `N ≥ 1`). -/
theorem forceDefect_norm_le_aux {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t C₀ : ℝ} (hE : ∀ x, ‖selfField ω f t x‖ ≤ C₀) {N : ℕ} (hN : 1 ≤ N) (Z : Config N)
    (i : Fin N) : ‖forceDefect ω f t Z i‖ ≤ 1 / shortCutoff N ^ 2 + C₀ := by
  have hε := shortCutoff_pos hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold forceDefect particleForce
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hE _))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hs : ‖∑ j ∈ Finset.univ.erase i, maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖ ≤
      N * (1 / shortCutoff N ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => maxCutoffKernel_norm_le hω hε _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le _ _
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * (N * (1 / shortCutoff N ^ 2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 / shortCutoff N ^ 2 := by field_simp

/-- `|P^l|, |B^l| ≤ 16 |Ψ| ε⁻²` for `0 < l ≤ 1` (`primPB_bdd`). -/
theorem primPB_poly_le {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (z z' : Phase) :
    |c.primP N l t z z'| ≤ 16 * |Ψ| * (1 / shortCutoff N ^ 2) ∧
      |c.primB N l t z z'| ≤ 16 * |Ψ| * (1 / shortCutoff N ^ 2) := by
  have h := primPB_bdd hχ hω hc hN ht hl0 hl1 z z'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNi : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hε := shortCutoff_pos hN
  set K := 1 / shortCutoff N ^ 2
  have hK : 0 ≤ K := by positivity
  have hP0 := abs_nonneg (c.primP N l t z z')
  have hB0 := abs_nonneg (c.primB N l t z z')
  have h2 : 2 * ((N : ℝ)⁻¹ * l * (8 * |Ψ| * K)) ≤ 16 * |Ψ| * K * l := by
    have := mul_le_mul_of_nonneg_right hNi (by positivity : 0 ≤ l * (8 * |Ψ| * K))
    nlinarith
  have hlB : l * |c.primB N l t z z'| ≤ 16 * |Ψ| * K * l := by nlinarith [mul_nonneg hl0.le hB0]
  refine ⟨?_, ?_⟩
  · have : 16 * |Ψ| * K * l ≤ 16 * |Ψ| * K := mul_le_of_le_one_right (by positivity) hl1
    nlinarith [mul_nonneg hl0.le hB0]
  · rw [mul_comm] at hlB
    exact le_of_mul_le_mul_right hlB hl0

/-- `|D^l_{ij}| ≤ 8|Ψ|ε⁻² + 16|Ψ|ε⁻² + 2 G (ε⁻² + |C|)` when `|g^l| ≤ G` (`|U| ≤ 8Ψε⁻²`,
`primPB_poly_le`, `forceDefect_norm_le_aux`). -/
theorem Dpair_poly_le {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {G : ℝ}
    (hg : ∀ z z', ‖c.gP N l t z z'‖ ≤ G) (Z : Config N) (i j : Fin N) :
    |c.Dpair N l t Z i j| ≤ 8 * |Ψ| * (1 / shortCutoff N ^ 2) + 16 * |Ψ| * (1 / shortCutoff N ^ 2) +
      2 * (G * (1 / shortCutoff N ^ 2 + |C|)) := by
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  have adm := hc.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε := shortCutoff_pos hN
  set K := 1 / shortCutoff N ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg (0 : Phase) 0)
  have hU := Ukernel_abs_le adm ht (s := 0) ⟨le_rfl, zero_le_one⟩ hKb (Z i) (Z j)
  rw [add_zero] at hU
  have hU' : |-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N| ≤ 8 * |Ψ| * K := by
    rw [abs_div, abs_neg, Nat.abs_cast, div_le_iff₀ hN0]
    have : 8 * Ψ * K ≤ 8 * |Ψ| * K := by gcongr; exact le_abs_self Ψ
    have h1 : 8 * |Ψ| * K ≤ 8 * |Ψ| * K * N := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hN)
    linarith
  have hB := (primPB_poly_le hχ hω hc hN ht hl0 hl1 (Z i) (Z j)).2
  have hω' : c.ω ∈ ({1, -1} : Set ℝ) := hc.2.1 ▸ hω
  have hE : ∀ x, ‖selfField c.ω c.f t x‖ ≤ |C| := fun x =>
    ((adm.bounds t ⟨by linarith [ht.1], by linarith [ht.2]⟩).field_le x).trans (le_abs_self C)
  have hF : ∀ k, ‖forceDefect c.ω c.f t Z k‖ ≤ K + |C| := fun k =>
    forceDefect_norm_le_aux hω' hE hN Z k
  have hin : ∀ k k', |inner ℝ (c.gP N l t (Z k) (Z k')) (forceDefect c.ω c.f t Z k)| ≤
      G * (K + |C|) := fun k k' =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg _ _) (hF k) (norm_nonneg _) hG)
  unfold AvgCtx.Dpair
  have h3 := hin i j
  have h4 := hin j i
  generalize -(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N = u at hU' ⊢
  generalize c.primB N l t (Z i) (Z j) = b at hB ⊢
  generalize inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i) = p at h3 ⊢
  generalize inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j) = q at h4 ⊢
  have e1 := abs_add_le (u + b + p) q
  have e2 := abs_add_le (u + b) p
  have e3 := abs_add_le u b
  linarith

/-- `|D^l_{ij}| ≤ (24|Ψ| + 2|C_s|(1 + |C|)) N³` from `|g^l| ≤ C_s l M` (`Dpair_poly_le`,
`ε⁻² ≤ N²`, `M ≤ N`). -/
theorem Dpair_poly_nat {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {Cs : ℝ}
    (hg : ∀ z z', ‖c.gP N l t z z'‖ ≤ Cs * l * Mscale N) (Z : Config N) (i j : Fin N) :
    |c.Dpair N l t Z i j| ≤ (24 * |Ψ| + 2 * (|Cs| * (1 + |C|))) * (N : ℝ) ^ 3 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK := inv_shortCutoff_sq_le hN
  have hε := shortCutoff_pos hN
  have hgl : ∀ z z', ‖c.gP N l t z z'‖ ≤ |Cs| * N := fun z z' => by
    refine (hg z z').trans ?_
    have hMs := Mscale_le_nat hN
    have hM0' : 0 ≤ Mscale N := by unfold Mscale; positivity
    calc Cs * l * Mscale N ≤ |Cs| * l * Mscale N := by gcongr; exact le_abs_self Cs
      _ ≤ |Cs| * 1 * N := by gcongr
      _ = |Cs| * N := by ring
  refine (Dpair_poly_le hχ hω hc hN ht hl0 hl1 hgl Z i j).trans ?_
  have hCs := abs_nonneg Cs
  have hΨ := abs_nonneg Ψ
  have hC := abs_nonneg C
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
  have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := pow_le_pow_right₀ hNr (by norm_num)
  have e1 : 8 * |Ψ| * (1 / shortCutoff N ^ 2) + 16 * |Ψ| * (1 / shortCutoff N ^ 2) ≤
      24 * |Ψ| * (N : ℝ) ^ 3 := by
    have : 1 / shortCutoff N ^ 2 ≤ (N : ℝ) ^ 3 := hK.trans hN23
    nlinarith
  have e2 : 1 / shortCutoff N ^ 2 + |C| ≤ (1 + |C|) * (N : ℝ) ^ 2 := by nlinarith
  have e3 : 2 * (|Cs| * N * (1 / shortCutoff N ^ 2 + |C|)) ≤
      2 * (|Cs| * (1 + |C|)) * (N : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * (|Cs| * N))
    have e : 2 * (|Cs| * N) * ((1 + |C|) * (N : ℝ) ^ 2) = 2 * (|Cs| * (1 + |C|)) * (N : ℝ) ^ 3 := by
      ring
    linarith
  linarith

/-- `|P^l_{ij}| ≤ 16 |Ψ| N²` for `0 < l ≤ 1`. -/
theorem primP_poly_nat {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (z z' : Phase) :
    |c.primP N l t z z'| ≤ 16 * |Ψ| * (N : ℝ) ^ 2 :=
  (primPB_poly_le hχ hω hc hN ht hl0 hl1 z z').1.trans
    (mul_le_mul_of_nonneg_left (inv_shortCutoff_sq_le hN) (by positivity))

/-- **Polynomial bound on `𝔇_N(w_i w_j)`** for velocities `≤ N²`:
`|𝔇_N(w_i w_j)| ≤ 8 M_χ (3 A₁ + 2) N⁶` with
`A₁ = e^{max(1,|C|)(T+2)} (2 + c₁) + (1 + c₁)`, `c₁ = |C|(T+2) + |C|`
(`Hvisit_sub_le_uniform`, `DNop_weightProd_le`, `r₀⁻² ≤ N`, `m⁻¹ ≤ N`). -/
theorem DNop_weightProd_poly {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {Mχ : ℝ}
    (hM0 : 0 ≤ Mχ) (hM : ∀ a b, |χ a - χ b| ≤ Mχ * |a - b|) {N : ℕ} (hN : 1 ≤ N)
    (hW : tauScale N * Real.log N ^ 2 ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {Z : Config N} (hZ : ∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) (i j : Fin N) :
    |DNop c.ω (fun s Y => c.weight N s Y i * c.weight N s Y j) t Z| ≤
      8 * Mχ * (3 * (Real.exp (max 1 |C| * (T + 2)) * (2 + (|C| * (T + 2) + |C|)) +
        (1 + (|C| * (T + 2) + |C|))) + 2) * (N : ℝ) ^ 6 := by
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc (N : ℝ) = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ 3 := pow_le_pow_right₀ hNr (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (max 1 |C| * (T + 2)) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = |C| * (T + 2) + |C| := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = E * (2 + c₁) + (1 + c₁) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]; have : 0 ≤ |C| * (T + 2) := mul_nonneg (abs_nonneg C) (by linarith)
    positivity
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  rw [← hE, ← hc₁, ← hA₁]
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWdef]; have := tauScale_pos hN; positivity
  have hW' : W ≤ 1 / 2 := hWdef ▸ hW
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.exp (max 1 |C| * (T + 2)) *
      (1 + ((N : ℝ) ^ 2 + |C| * (T + 2) + |C|)) + ((N : ℝ) ^ 2 + |C| * (T + 2) + |C|) :=
    ⟨_, rfl⟩
  obtain ⟨LH, hLHdef⟩ : ∃ LH : ℝ, LH = 2 * W * (3 / r0Scale N ^ 2) * Λ + 2 / mScale N :=
    ⟨_, rfl⟩
  have hr0 := r0Scale_pos hN
  have hm0 := mScale_pos hN
  have hΛb : Λ ≤ A₁ * (N : ℝ) ^ 2 := by
    have e : (N : ℝ) ^ 2 + |C| * (T + 2) + |C| = (N : ℝ) ^ 2 + c₁ := by rw [hc₁]; ring
    rw [hΛ, e, ← hE, hA₁]
    have k1 : 1 + ((N : ℝ) ^ 2 + c₁) ≤ (2 + c₁) * (N : ℝ) ^ 2 := by nlinarith
    have k2 : (N : ℝ) ^ 2 + c₁ ≤ (1 + c₁) * (N : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left k1 hE0
    nlinarith
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ, ← hE]
    have e : (N : ℝ) ^ 2 + |C| * (T + 2) + |C| = (N : ℝ) ^ 2 + c₁ := by rw [hc₁]; ring
    rw [e]
    positivity
  have hLH0 : 0 ≤ LH := by
    rw [hLHdef]
    have h1 : 0 ≤ 2 * W * (3 / r0Scale N ^ 2) := by positivity
    have h2 : 0 ≤ 2 / mScale N := by positivity
    exact add_nonneg (mul_nonneg h1 hΛ0) h2
  have hLHb : LH ≤ (3 * A₁ + 2) * (N : ℝ) ^ 3 := by
    have hr := inv_r0Scale_sq_le hN
    have hmi := inv_mScale_le hN
    have k1 : 2 * W * (3 / r0Scale N ^ 2) ≤ 3 * N := by
      have : 3 / r0Scale N ^ 2 = 3 * (1 / r0Scale N ^ 2) := by ring
      rw [this]
      have h3 : 0 ≤ 3 * (1 / r0Scale N ^ 2) := by positivity
      calc 2 * W * (3 * (1 / r0Scale N ^ 2)) ≤ 1 * (3 * (1 / r0Scale N ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith [hW']) h3
        _ ≤ 3 * N := by linarith
    have k2 : 2 * W * (3 / r0Scale N ^ 2) * Λ ≤ 3 * N * (A₁ * (N : ℝ) ^ 2) :=
      mul_le_mul k1 hΛb hΛ0 (by positivity)
    have k3 : 2 / mScale N ≤ 2 * (N : ℝ) ^ 3 := by
      have : 2 / mScale N = 2 * (1 / mScale N) := by ring
      rw [this]; linarith
    have e : 3 * (N : ℝ) * (A₁ * (N : ℝ) ^ 2) = 3 * A₁ * (N : ℝ) ^ 3 := by ring
    have e2 : (3 * A₁ + 2) * (N : ℝ) ^ 3 = 3 * A₁ * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 3 := by ring
    rw [hLHdef, e2]
    linarith
  have hH : ∀ t' : ℝ, |t' - t| ≤ 1 / 2 → ∀ (w w' : Phase) (k l : Fin N),
      |c.Hvisit N t' w w' - c.Hvisit N t (Z k) (Z l)| ≤
        LH * (dist w (Z k) + dist w' (Z l) + 2 * |t' - t|) := fun t' htt w w' k l => by
    have := Hvisit_sub_le_uniform (w := w) (w' := w') hω hc.2.1 hc.2.2 hN hW ht htt
      (hZ k) (hZ l)
    rw [hLHdef, hWdef, hΛ]
    exact this
  have h := DNop_weightProd_le hχ hc.1 hM0 hM hN hLH0 hH i j
  have hX := norm_one_particleField_le (hc.2.1 ▸ hω) hN Z hZ
  refine h.trans ?_
  have k : 8 * Mχ * N * LH ≤ 8 * Mχ * N * ((3 * A₁ + 2) * (N : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hLHb (by positivity)
  calc 8 * Mχ * N * LH * ‖((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)‖
      ≤ 8 * Mχ * N * ((3 * A₁ + 2) * (N : ℝ) ^ 3) * (N : ℝ) ^ 2 :=
        mul_le_mul k hX (norm_nonneg _) (by positivity)
    _ = 8 * Mχ * (3 * A₁ + 2) * (N : ℝ) ^ 6 := by ring

/-- **Bound on `𝔇_N w_i`** from a Lipschitz bound for `H` at the base point:
`|𝔇_N w_i| ≤ 4 M_χ N L_H ‖(1, particleField Z)‖` (`norm_fderiv_le_of_lip'`, which also covers the
non-differentiable case, where the `fderiv` is `0`; the one-weight form of `DNop_weightProd_le`). -/
theorem DNop_weight_le {c : AvgCtx} {χ : ℝ → ℝ} (hcχ : c.χ = χ)
    {Mχ : ℝ} (hM0 : 0 ≤ Mχ) (hM : ∀ a b, |χ a - χ b| ≤ Mχ * |a - b|) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} {Z : Config N} {LH : ℝ} (hLH : 0 ≤ LH)
    (hH : ∀ t' : ℝ, |t' - t| ≤ 1 / 2 → ∀ (w w' : Phase) (k l : Fin N),
      |c.Hvisit N t' w w' - c.Hvisit N t (Z k) (Z l)| ≤
        LH * (dist w (Z k) + dist w' (Z l) + 2 * |t' - t|)) (i : Fin N) :
    |DNop c.ω (fun s Y => c.weight N s Y i) t Z| ≤
      4 * Mχ * N * LH * ‖((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)‖ := by
  unfold DNop
  set P : ℝ × Config N → ℝ := fun q => c.weight N q.1 q.2 i with hP
  have hfd : ‖fderiv ℝ P (t, Z)‖ ≤ 4 * Mχ * N * LH := by
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds (t, Z) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    set δ := ‖q - (t, Z)‖ with hδ
    have h1 : |q.1 - t| ≤ δ := by
      have := norm_fst_le (q - (t, Z)); simpa [Real.norm_eq_abs] using this
    have h2 : ∀ k, dist (q.2 k) (Z k) ≤ δ := fun k => by
      rw [dist_eq_norm]
      have e : q.2 k - Z k = (q - (t, Z)).2 k := rfl
      rw [e]
      exact (norm_le_pi_norm _ k).trans (norm_snd_le _)
    have ht' : |q.1 - t| ≤ 1 / 2 := by linarith
    have hwi := weight_sub_le_of_H hcχ hM0 hM hN hLH hH ht' h1 h2 i
    simp only [hP, Real.norm_eq_abs]
    calc |c.weight N q.1 q.2 i - c.weight N t Z i| ≤ Mχ * (N * (LH * (4 * δ))) := hwi
      _ = 4 * Mχ * N * LH * δ := by ring
  have := (fderiv ℝ P (t, Z)).le_opNorm
    ((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)
  rw [Real.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))

/-- **Polynomial bound on `𝔇_N w_i`** for velocities `≤ N²` (the one-weight form of
`DNop_weightProd_poly`, same proof): `|𝔇_N w_i| ≤ 4 M_χ (3 A₁ + 2) N⁶` with
`A₁ = e^{max(1,|C|)(T+2)} (2 + c₁) + (1 + c₁)`, `c₁ = |C|(T+2) + |C|`
(`Hvisit_sub_le_uniform`, `DNop_weight_le`, `r₀⁻² ≤ N`, `m⁻¹ ≤ N`). -/
theorem DNop_weight_poly {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {Mχ : ℝ}
    (hM0 : 0 ≤ Mχ) (hM : ∀ a b, |χ a - χ b| ≤ Mχ * |a - b|) {N : ℕ} (hN : 1 ≤ N)
    (hW : tauScale N * Real.log N ^ 2 ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {Z : Config N} (hZ : ∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) (i : Fin N) :
    |DNop c.ω (fun s Y => c.weight N s Y i) t Z| ≤
      4 * Mχ * (3 * (Real.exp (max 1 |C| * (T + 2)) * (2 + (|C| * (T + 2) + |C|)) +
        (1 + (|C| * (T + 2) + |C|))) + 2) * (N : ℝ) ^ 6 := by
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc (N : ℝ) = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ 3 := pow_le_pow_right₀ hNr (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (max 1 |C| * (T + 2)) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = |C| * (T + 2) + |C| := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = E * (2 + c₁) + (1 + c₁) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]; have : 0 ≤ |C| * (T + 2) := mul_nonneg (abs_nonneg C) (by linarith)
    positivity
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  rw [← hE, ← hc₁, ← hA₁]
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWdef]; have := tauScale_pos hN; positivity
  have hW' : W ≤ 1 / 2 := hWdef ▸ hW
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.exp (max 1 |C| * (T + 2)) *
      (1 + ((N : ℝ) ^ 2 + |C| * (T + 2) + |C|)) + ((N : ℝ) ^ 2 + |C| * (T + 2) + |C|) :=
    ⟨_, rfl⟩
  obtain ⟨LH, hLHdef⟩ : ∃ LH : ℝ, LH = 2 * W * (3 / r0Scale N ^ 2) * Λ + 2 / mScale N :=
    ⟨_, rfl⟩
  have hr0 := r0Scale_pos hN
  have hm0 := mScale_pos hN
  have hΛb : Λ ≤ A₁ * (N : ℝ) ^ 2 := by
    have e : (N : ℝ) ^ 2 + |C| * (T + 2) + |C| = (N : ℝ) ^ 2 + c₁ := by rw [hc₁]; ring
    rw [hΛ, e, ← hE, hA₁]
    have k1 : 1 + ((N : ℝ) ^ 2 + c₁) ≤ (2 + c₁) * (N : ℝ) ^ 2 := by nlinarith
    have k2 : (N : ℝ) ^ 2 + c₁ ≤ (1 + c₁) * (N : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left k1 hE0
    nlinarith
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ, ← hE]
    have e : (N : ℝ) ^ 2 + |C| * (T + 2) + |C| = (N : ℝ) ^ 2 + c₁ := by rw [hc₁]; ring
    rw [e]
    positivity
  have hLH0 : 0 ≤ LH := by
    rw [hLHdef]
    have h1 : 0 ≤ 2 * W * (3 / r0Scale N ^ 2) := by positivity
    have h2 : 0 ≤ 2 / mScale N := by positivity
    exact add_nonneg (mul_nonneg h1 hΛ0) h2
  have hLHb : LH ≤ (3 * A₁ + 2) * (N : ℝ) ^ 3 := by
    have hr := inv_r0Scale_sq_le hN
    have hmi := inv_mScale_le hN
    have k1 : 2 * W * (3 / r0Scale N ^ 2) ≤ 3 * N := by
      have : 3 / r0Scale N ^ 2 = 3 * (1 / r0Scale N ^ 2) := by ring
      rw [this]
      have h3 : 0 ≤ 3 * (1 / r0Scale N ^ 2) := by positivity
      calc 2 * W * (3 * (1 / r0Scale N ^ 2)) ≤ 1 * (3 * (1 / r0Scale N ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith [hW']) h3
        _ ≤ 3 * N := by linarith
    have k2 : 2 * W * (3 / r0Scale N ^ 2) * Λ ≤ 3 * N * (A₁ * (N : ℝ) ^ 2) :=
      mul_le_mul k1 hΛb hΛ0 (by positivity)
    have k3 : 2 / mScale N ≤ 2 * (N : ℝ) ^ 3 := by
      have : 2 / mScale N = 2 * (1 / mScale N) := by ring
      rw [this]; linarith
    have e : 3 * (N : ℝ) * (A₁ * (N : ℝ) ^ 2) = 3 * A₁ * (N : ℝ) ^ 3 := by ring
    have e2 : (3 * A₁ + 2) * (N : ℝ) ^ 3 = 3 * A₁ * (N : ℝ) ^ 3 + 2 * (N : ℝ) ^ 3 := by ring
    rw [hLHdef, e2]
    linarith
  have hH : ∀ t' : ℝ, |t' - t| ≤ 1 / 2 → ∀ (w w' : Phase) (k l : Fin N),
      |c.Hvisit N t' w w' - c.Hvisit N t (Z k) (Z l)| ≤
        LH * (dist w (Z k) + dist w' (Z l) + 2 * |t' - t|) := fun t' htt w w' k l => by
    have := Hvisit_sub_le_uniform (w := w) (w' := w') hω hc.2.1 hc.2.2 hN hW ht htt
      (hZ k) (hZ l)
    rw [hLHdef, hWdef, hΛ]
    exact this
  have h := DNop_weight_le hc.1 hM0 hM hN hLH0 hH i
  have hX := norm_one_particleField_le (hc.2.1 ▸ hω) hN Z hZ
  refine h.trans ?_
  have k : 4 * Mχ * N * LH ≤ 4 * Mχ * N * ((3 * A₁ + 2) * (N : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hLHb (by positivity)
  calc 4 * Mχ * N * LH * ‖((1 : ℝ), particleField (maxCutoffKernel c.ω (shortCutoff N)) Z)‖
      ≤ 4 * Mχ * N * ((3 * A₁ + 2) * (N : ℝ) ^ 3) * (N : ℝ) ^ 2 :=
        mul_le_mul k hX (norm_nonneg _) (by positivity)
    _ = 4 * Mχ * (3 * A₁ + 2) * (N : ℝ) ^ 6 := by ring

/-- Elementary bound for one term of `Q`: for `0 ≤ p ≤ 1`,
`|p D₁ + (1 - p) D₂ + G (P₁ - P₂)| ≤ |D₁| + |D₂| + |G| (|P₁| + |P₂|)`. -/
theorem pair_term_abs_le {p D₁ D₂ G P₁ P₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |p * D₁ + (1 - p) * D₂ + G * (P₁ - P₂)| ≤ |D₁| + |D₂| + |G| * (|P₁| + |P₂|) := by
  have k1 : |p * D₁| ≤ |D₁| := by
    rw [abs_mul, abs_of_nonneg hp0]; exact mul_le_of_le_one_left (abs_nonneg _) hp1
  have k2 : |(1 - p) * D₂| ≤ |D₂| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have k3 : |G * (P₁ - P₂)| ≤ |G| * (|P₁| + |P₂|) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  have k4 := abs_add_le (p * D₁ + (1 - p) * D₂) (G * (P₁ - P₂))
  have k5 := abs_add_le (p * D₁) ((1 - p) * D₂)
  linarith

/-- A sum over the pairs `i < j` of terms bounded by `B` is bounded by `N² B`. -/
theorem abs_sum_pairs_le {N : ℕ} (F : Fin N → Fin N → ℝ) {B : ℝ} (hF : ∀ i j, |F i j| ≤ B) :
    |∑ i, ∑ j ∈ Finset.Ioi i, F i j| ≤ (N : ℝ) * ((N : ℝ) * B) := by
  have hB : 0 ≤ B ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hF ⟨0, h⟩ ⟨0, h⟩))
  rcases hB with hB | hN0
  · have hcard : ∀ i : Fin N, ((Finset.Ioi i).card : ℝ) ≤ N := fun i => by
      have := Finset.card_le_univ (Finset.Ioi i)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc |∑ i, ∑ j ∈ Finset.Ioi i, F i j| ≤ ∑ i, ∑ j ∈ Finset.Ioi i, |F i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, B :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hF i j
      _ ≤ ∑ i : Fin N, (N : ℝ) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hcard i) hB
      _ = (N : ℝ) * ((N : ℝ) * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · subst hN0; simp

end CoulombCutoff
