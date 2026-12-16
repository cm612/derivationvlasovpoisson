module

public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Characteristics of a classical solution

Realises "classical Vlasov--Poisson theory: characteristics `φ_{t,s}`" (infrastructure I4; node
A.I4.1; rev4 `eq:bounds` discussion, R4.2.1 and R4.4.1). `φ s t z` is the position at time `s` of the
characteristic through `z` at time `t` (`IsVlasovCharacteristic`). A classical solution has a jointly
continuous bounded field `E`, `C¹` in `x` with `∇ₓE` jointly continuous (REVIEW_FINDINGS F7), so
the characteristic field `(v, E(t, x))` is locally Lipschitz in `(x, v)` (uniformly for `t` in a
compact interval) and bounded in the force component: existence, uniqueness and the group law follow
from the classical Picard--Lindelöf theory, without the Osgood argument.
Differs from the paper: the paper takes the flow for granted; here existence, uniqueness, the
group law and continuity are separate statements. Existence: the field is truncated (clamping `t`
to `[-n, n]` and retracting `x` radially onto a ball), the truncated field is globally Lipschitz
(`exists_global_solution`), an a priori bound shows the truncated solution does not see the
truncation, and uniqueness glues the solutions for different `n`.

Main declarations: `exists_vlasovCharacteristic`, `IsVlasovCharacteristic.unique`,
`IsVlasovCharacteristic.comp`, `IsVlasovCharacteristic.continuous`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Metric


open Set Metric

section Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided Gronwall estimate for two solutions of `ẏ = F(r, y)` on `[c, d]` staying in a set
`S` on which every `F r` is `K`-Lipschitz. -/
theorem dist_le_of_solutions_Icc {F : ℝ → E → E} {S : Set E} {K : NNReal} {c d : ℝ}
    (hF : ∀ t ∈ Icc c d, LipschitzOnWith K (F t) S) {f g : ℝ → E}
    (hf : ∀ t ∈ Icc c d, HasDerivAt f (F t (f t)) t) (hfS : ∀ t ∈ Icc c d, f t ∈ S)
    (hg : ∀ t ∈ Icc c d, HasDerivAt g (F t (g t)) t) (hgS : ∀ t ∈ Icc c d, g t ∈ S)
    {a t : ℝ} (ha : a ∈ Icc c d) (ht : t ∈ Icc c d) :
    dist (f t) (g t) ≤ dist (f a) (g a) * Real.exp (K * |t - a|) := by
  have fwd : ∀ (F : ℝ → E → E) (f g : ℝ → E) (c d : ℝ),
      (∀ t ∈ Icc c d, LipschitzOnWith K (F t) S) →
      (∀ t ∈ Icc c d, HasDerivAt f (F t (f t)) t) → (∀ t ∈ Icc c d, f t ∈ S) →
      (∀ t ∈ Icc c d, HasDerivAt g (F t (g t)) t) → (∀ t ∈ Icc c d, g t ∈ S) →
      ∀ a t, a ∈ Icc c d → t ∈ Icc c d → a ≤ t →
      dist (f t) (g t) ≤ dist (f a) (g a) * Real.exp (K * (t - a)) := by
    intro F f g c d hF hf hfS hg hgS a t ha ht hat
    have hsub : Icc a t ⊆ Icc c d := Icc_subset_Icc ha.1 ht.2
    exact dist_le_of_trajectories_ODE_of_mem (v := F) (s := fun _ => S) (K := K) (f := f) (g := g)
      (a := a) (b := t) (δ := dist (f a) (g a))
      (fun r hr => hF r (hsub ⟨hr.1, hr.2.le⟩))
      (fun r hr => (hf r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr => (hf r (hsub ⟨hr.1, hr.2.le⟩)).hasDerivWithinAt)
      (fun r hr => hfS r (hsub ⟨hr.1, hr.2.le⟩))
      (fun r hr => (hg r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr => (hg r (hsub ⟨hr.1, hr.2.le⟩)).hasDerivWithinAt)
      (fun r hr => hgS r (hsub ⟨hr.1, hr.2.le⟩)) le_rfl t ⟨hat, le_rfl⟩
  rcases le_total a t with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact fwd F f g c d hF hf hfS hg hgS a t ha ht h
  · rw [abs_of_nonpos (by linarith)]
    have hF' : ∀ r ∈ Icc (-d) (-c), LipschitzOnWith K (fun y => -F (-r) y) S := fun r hr => by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      simpa [dist_neg_neg] using (hF (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).dist_le_mul x hx y hy
    have key := fwd (fun r y => -F (-r) y) (fun r => f (-r)) (fun r => g (-r)) (-d) (-c) hF'
      (fun r hr => by
        have := (hf (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (fun r hr => hfS _ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (fun r hr => by
        have := (hg (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (fun r hr => hgS _ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (-a) (-t) ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by linarith)
    have e : -t - -a = -(t - a) := by ring
    simpa [e] using key

end Gronwall



open Set Metric

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial retraction of `E` onto the closed ball of radius `R > 0`: `x / max 1 (‖x‖ / R)`. -/
noncomputable def radialRetraction (R : ℝ) (x : E) : E := (max 1 (‖x‖ / R))⁻¹ • x

/-- The radial retraction fixes the ball. -/
theorem radialRetraction_of_norm_le {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialRetraction R x = x := by
  have : ‖x‖ / R ≤ 1 := (div_le_one hR).2 hx
  simp [radialRetraction, max_eq_left this]

/-- The radial retraction lands in the ball. -/
theorem norm_radialRetraction_le {R : ℝ} (hR : 0 < R) (x : E) : ‖radialRetraction R x‖ ≤ R := by
  have h1 : (1 : ℝ) ≤ max 1 (‖x‖ / R) := le_max_left _ _
  have h0 : 0 < max 1 (‖x‖ / R) := by linarith
  rw [radialRetraction, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]
  rcases le_total (‖x‖ / R) 1 with h | h
  · rw [max_eq_left h]; have := (div_le_one hR).1 h; linarith
  · rw [max_eq_right h]; rw [le_div_iff₀ hR] at h; rw [div_mul_cancel₀ _ hR.ne']

/-- The radial retraction is `2`-Lipschitz. -/
theorem lipschitzWith_radialRetraction {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialRetraction (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  set a := max 1 (‖x‖ / R) with ha
  set b := max 1 (‖y‖ / R) with hb
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : |b - a| ≤ ‖x - y‖ / R := by
    have := abs_max_sub_max_le_abs (‖y‖ / R) (‖x‖ / R) 1
    rw [max_comm (‖y‖ / R), max_comm (‖x‖ / R)] at this
    refine this.trans ?_
    rw [← sub_div, abs_div, abs_of_pos hR]
    gcongr
    exact (abs_norm_sub_norm_le y x).trans (by rw [norm_sub_rev])
  have hy : ‖y‖ ≤ b * R := by
    have : ‖y‖ / R ≤ b := le_max_right _ _
    rwa [div_le_iff₀ hR] at this
  have e : radialRetraction R x - radialRetraction R y =
      a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by
    simp only [radialRetraction, ← ha, ← hb, smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, Real.norm_eq_abs]
  have h1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have h2 : |a⁻¹ - b⁻¹| * ‖y‖ ≤ ‖x - y‖ := by
    have : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos ha0 hb0)]
    calc |b - a| / (a * b) * ‖y‖ ≤ (‖x - y‖ / R) / (a * b) * (b * R) := by gcongr
      _ = ‖x - y‖ / a := by field_simp
      _ ≤ ‖x - y‖ := div_le_self (norm_nonneg _) ha1
  have h3 : a⁻¹ * ‖x - y‖ ≤ ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  simp only [NNReal.coe_ofNat]
  nlinarith

end Retraction


section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean value bound on a symmetric interval. -/
theorem norm_sub_le_of_hasDerivAt_Icc {γ γ' : ℝ → E} {T B s t : ℝ}
    (h : ∀ r ∈ Icc (-T) T, HasDerivAt γ (γ' r) r) (hb : ∀ r ∈ Icc (-T) T, ‖γ' r‖ ≤ B)
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖γ t - γ s‖ ≤ B * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := γ) (f' := γ')
    (s := Icc (-T) T) (x := s) (y := t) (C := B) (fun r hr => (h r hr).hasDerivWithinAt) hb
    (convex_Icc _ _) hs ht
  simpa [Real.norm_eq_abs] using this

end Local

/-- Radius containing every characteristic arc on `[-T, T]` that starts (at a time of `[-T, T]`)
in the ball of radius `ρ`, for a force bounded by `C`. -/
def vlasovRadius (T C ρ : ℝ) : ℝ := ρ + 2 * T * (ρ + 2 * T * C) + (ρ + 2 * T * C)

/-- A priori bound for solutions of `(ẋ, v̇) = (v, g)` with `‖g‖ ≤ C` on `[-T, T]`. -/
theorem norm_le_vlasovRadius {γ : ℝ → Phase} {g : ℝ → Pos} {T C ρ s t : ℝ} (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hγ : ∀ r ∈ Icc (-T) T, HasDerivAt γ ((γ r).2, g r) r)
    (hg : ∀ r ∈ Icc (-T) T, ‖g r‖ ≤ C) (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T)
    (hρ : ‖γ s‖ ≤ ρ) : ‖γ t‖ ≤ vlasovRadius T C ρ := by
  have hts : ∀ r ∈ Icc (-T) T, |r - s| ≤ 2 * T := fun r hr => by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs.1, hs.2]
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have h2 : ∀ r ∈ Icc (-T) T, HasDerivAt (fun u => (γ u).2) (g r) r := fun r hr =>
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ r)).comp_hasDerivAt r (hγ r hr))
  have h1 : ∀ r ∈ Icc (-T) T, HasDerivAt (fun u => (γ u).1) (γ r).2 r := fun r hr =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ r)).comp_hasDerivAt r (hγ r hr))
  have hv : ∀ r ∈ Icc (-T) T, ‖(γ r).2‖ ≤ ρ + 2 * T * C := fun r hr => by
    have := norm_sub_le_of_hasDerivAt_Icc h2 hg hs hr
    have h3 : ‖(γ s).2‖ ≤ ρ := (norm_snd_le _).trans hρ
    have h4 : C * |r - s| ≤ C * (2 * T) := by gcongr; exact hts r hr
    calc ‖(γ r).2‖ ≤ ‖(γ r).2 - (γ s).2‖ + ‖(γ s).2‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith
  have hx := norm_sub_le_of_hasDerivAt_Icc h1 (fun r hr => hv r hr) hs ht
  have h5 : ‖(γ s).1‖ ≤ ρ := (norm_fst_le _).trans hρ
  have h6 : (ρ + 2 * T * C) * |t - s| ≤ (ρ + 2 * T * C) * (2 * T) := by
    gcongr; exact hts t ht
  have hx' : ‖(γ t).1‖ ≤ ρ + 2 * T * (ρ + 2 * T * C) := by
    calc ‖(γ t).1‖ ≤ ‖(γ t).1 - (γ s).1‖ + ‖(γ s).1‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by nlinarith
  rw [vlasovRadius, Prod.norm_def]
  refine max_le (by nlinarith [hv t ht]) (by nlinarith [hv t ht, mul_nonneg hT hC])

/-- Speed bound for solutions of `(ẋ, v̇) = (v, g)` in a ball. -/
theorem norm_sub_le_of_vlasov {γ : ℝ → Phase} {g : ℝ → Pos} {T C R s t : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hγ : ∀ r ∈ Icc (-T) T, HasDerivAt γ ((γ r).2, g r) r)
    (hg : ∀ r ∈ Icc (-T) T, ‖g r‖ ≤ C) (hγR : ∀ r ∈ Icc (-T) T, ‖γ r‖ ≤ R)
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖γ t - γ s‖ ≤ (R + C) * |t - s| :=
  norm_sub_le_of_hasDerivAt_Icc hγ (fun r hr => by
    rw [Prod.norm_def]
    exact max_le (by linarith [(norm_snd_le (γ r)).trans (hγR r hr)]) (by linarith [hg r hr])) hs ht

section VP

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- The self field is Lipschitz in `x` on balls, uniformly for `t ∈ [-T, T]`. -/
theorem IsClassicalVPSolution.exists_lipschitzOn (hf : IsClassicalVPSolution ω f) (T R : ℝ) :
    ∃ L : NNReal, ∀ t ∈ Icc (-T) T, LipschitzOnWith L (selfField ω f t) (closedBall (0 : Pos) R) := by
  have hK : IsCompact (Icc (-T) T ×ˢ closedBall (0 : Pos) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.field_fderiv_continuous.continuousOn
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x _ => hf.field_differentiable t x)
    (fun x hx => ?_) (convex_closedBall _ _)
  have := hC (t, x) ⟨ht, hx⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact this.trans (Real.le_coe_toNNReal C)

/-- The self field is bounded by a nonnegative constant on `[-T, T] × ℝ³`. -/
theorem IsClassicalVPSolution.exists_bound (hf : IsClassicalVPSolution ω f) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ∀ x, ‖selfField ω f t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.field_bounded T
  exact ⟨max C 0, le_max_right _ _, fun t ht x => (hC t ht x).trans (le_max_left _ _)⟩

/-- Local Lipschitz bound for the characteristic field `(v, G)` from one for `G`. -/
theorem lipschitzOnWith_vlasovField {G : ℝ → Pos → Pos} {L : NNReal} {R : ℝ} {t : ℝ}
    (h : LipschitzOnWith L (G t) (closedBall (0 : Pos) R)) :
    LipschitzOnWith (max 1 L) (vlasovField G t) (closedBall (0 : Phase) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have hzR : ‖z.1‖ ≤ R := (norm_fst_le z).trans (by simpa using hz)
  have hz'R : ‖z'.1‖ ≤ R := (norm_fst_le z').trans (by simpa using hz')
  have h1 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist (G t z.1) (G t z'.1) ≤ L * dist z z' :=
    ((h.dist_le_mul _ (by simpa using hzR) _ (by simpa using hz'R))).trans
      (by gcongr; rw [Prod.dist_eq]; exact le_max_left _ _)
  have hm : (1 : ℝ) ≤ ((max 1 L : NNReal) : ℝ) := by exact_mod_cast le_max_left _ _
  have hK : (L : ℝ) ≤ ((max 1 L : NNReal) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [vlasovField, vlasovField, Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]

end VP

section VP2

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniqueness on a compact time interval for solutions of the characteristic ODE. -/
theorem vlasov_solutions_eq_Icc (hf : IsClassicalVPSolution ω f) {γ₁ γ₂ : ℝ → Phase} {c d a : ℝ}
    (h₁ : ∀ t ∈ Icc c d, HasDerivAt γ₁ (vlasovField (selfField ω f) t (γ₁ t)) t)
    (h₂ : ∀ t ∈ Icc c d, HasDerivAt γ₂ (vlasovField (selfField ω f) t (γ₂ t)) t)
    (ha : a ∈ Icc c d) (hγ : γ₁ a = γ₂ a) : ∀ t ∈ Icc c d, γ₁ t = γ₂ t := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    (f := γ₁) (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt)
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    (f := γ₂) (fun t ht => (h₂ t ht).continuousAt.continuousWithinAt)
  set T : ℝ := max |c| |d| with hT
  have hsub : Icc c d ⊆ Icc (-T) T := fun t ht => by
    constructor
    · have := neg_abs_le c; have := le_max_left |c| |d|; linarith [ht.1]
    · have := le_abs_self d; have := le_max_right |c| |d|; linarith [ht.2]
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOn T (max R₁ R₂)
  intro t ht
  have key := dist_le_of_solutions_Icc (F := vlasovField (selfField ω f)) (S := closedBall (0 : Phase) (max R₁ R₂))
    (K := max 1 L) (c := c) (d := d)
    (fun t ht => lipschitzOnWith_vlasovField (hL t (hsub ht))) h₁
    (fun t ht => by simpa using (hR₁ t ht).trans (le_max_left _ _)) h₂
    (fun t ht => by simpa using (hR₂ t ht).trans (le_max_right _ _)) ha ht
  rw [hγ, dist_self, zero_mul] at key
  exact dist_le_zero.1 key

/-- Uniqueness of the characteristic flow (A.I4.1; classical Picard--Lindelöf, the field being locally Lipschitz in `z`). -/
theorem IsVlasovCharacteristic.unique_aux (hf : IsClassicalVPSolution ω f) {φ φ' : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (h' : IsVlasovCharacteristic ω f φ') : φ = φ' := by
  funext t s z
  have := vlasov_solutions_eq_Icc hf (γ₁ := fun r => φ r s z) (γ₂ := fun r => φ' r s z)
    (c := -(max |s| |t|)) (d := max |s| |t|) (a := s)
    (fun r _ => h.deriv s z r) (fun r _ => h'.deriv s z r)
    ⟨by have := neg_abs_le s; have := le_max_left |s| |t|; linarith,
     by have := le_abs_self s; have := le_max_left |s| |t|; linarith⟩
    (by rw [h.self, h'.self]) t
    ⟨by have := neg_abs_le t; have := le_max_right |s| |t|; linarith,
     by have := le_abs_self t; have := le_max_right |s| |t|; linarith⟩
  exact this

/-- Group law (A.I4.1). -/
theorem IsVlasovCharacteristic.comp_aux (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (h : IsVlasovCharacteristic ω f φ) (s t r : ℝ) (z : Phase) :
    φ s t (φ t r z) = φ s r z := by
  have := vlasov_solutions_eq_Icc hf (γ₁ := fun u => φ u t (φ t r z)) (γ₂ := fun u => φ u r z)
    (c := -(max |s| (max |t| |r|))) (d := max |s| (max |t| |r|)) (a := t)
    (fun u _ => h.deriv t _ u) (fun u _ => h.deriv r z u)
    ⟨by have := neg_abs_le t; have := le_max_left |t| |r|; have := le_max_right |s| (max |t| |r|); linarith,
     by have := le_abs_self t; have := le_max_left |t| |r|; have := le_max_right |s| (max |t| |r|); linarith⟩
    (by simp only [h.self]) s
    ⟨by have := neg_abs_le s; have := le_max_left |s| (max |t| |r|); linarith,
     by have := le_abs_self s; have := le_max_left |s| (max |t| |r|); linarith⟩
  exact this

end VP2

section Existence

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- The truncated self field: clamp `t` to `[-T, T]` and retract `x` onto the ball of radius `R`. -/
noncomputable def truncField (ω : ℝ) (f : ℝ → Phase → ℝ) (T R : ℝ) (t : ℝ) (x : Pos) : Pos :=
  selfField ω f (max (-T) (min T t)) (radialRetraction R x)

/-- Clamping lands in `[-T, T]`. -/
theorem max_neg_min_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : max (-T) (min T t) ∈ Icc (-T) T :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The truncated field agrees with the field inside the truncation region. -/
theorem truncField_eq {T R t : ℝ} {x : Pos} (hR : 0 < R) (ht : t ∈ Icc (-T) T) (hx : ‖x‖ ≤ R) :
    truncField ω f T R t x = selfField ω f t x := by
  rw [truncField, radialRetraction_of_norm_le hR hx,
    show max (-T) (min T t) = t from by rw [min_eq_right ht.2, max_eq_right ht.1]]

/-- A solution of the truncated characteristic equation exists for every initial datum, and for
`|s| ≤ T` it solves the true characteristic equation on `[-T, T]`. -/
theorem exists_truncated_solution (hf : IsClassicalVPSolution ω f) {T : ℝ} (hT : 0 ≤ T) (s : ℝ)
    (z : Phase) : ∃ y : ℝ → Phase, y s = z ∧ (|s| ≤ T → ∀ t ∈ Icc (-T) T,
      HasDerivAt y (vlasovField (selfField ω f) t (y t)) t) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound T
  set R : ℝ := max 1 (vlasovRadius T C ‖z‖) with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOn T R
  have hlip : ∀ t, LipschitzWith (L * 2) (truncField ω f T R t) := fun t => by
    have hc := max_neg_min_mem_Icc hT t
    have h := (hL _ hc).comp (lipschitzWith_radialRetraction (E := Pos) hR).lipschitzOnWith
      (s := univ) (fun x _ => by simpa using norm_radialRetraction_le hR x)
    have := lipschitzOnWith_univ.1 h
    exact this
  have hcont : Continuous (fun p : ℝ × Pos => truncField ω f T R p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × Pos => (max (-T) (min T p.1), radialRetraction R p.2)) :=
      (by fun_prop : Continuous fun p : ℝ × Pos => max (-T) (min T p.1)).prodMk
        ((lipschitzWith_radialRetraction (E := Pos) hR).continuous.comp continuous_snd)
    exact hf.field_continuous.comp h1
  have hFlip : ∀ t, LipschitzWith (max 1 (L * 2)) (vlasovField (truncField ω f T R) t) :=
    fun t => lipschitzWith_vlasovField hlip t
  have hFcont : Continuous (Function.uncurry (vlasovField (truncField ω f T R))) := by
    have : Continuous fun p : ℝ × Phase => truncField ω f T R p.1 p.2.1 :=
      hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  obtain ⟨y, hy0, hy⟩ := exists_global_solution hFcont hFlip s z
  refine ⟨y, hy0, fun hs t ht => ?_⟩
  have hbd : ∀ r ∈ Icc (-T) T, ‖truncField ω f T R r (y r).1‖ ≤ C := fun r _ =>
    hC _ (max_neg_min_mem_Icc hT r) _
  have hyR : ∀ r ∈ Icc (-T) T, ‖y r‖ ≤ R := fun r hr =>
    (norm_le_vlasovRadius (γ := y) (g := fun r => truncField ω f T R r (y r).1) hT hC0
      (fun r _ => hy r) hbd (s := s) (t := r) (ρ := ‖z‖)
      (by rw [abs_le] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩) hr
      (by rw [hy0])).trans (le_max_right _ _)
  have := hy t
  have heq : vlasovField (truncField ω f T R) t (y t) = vlasovField (selfField ω f) t (y t) := by
    rw [vlasovField, vlasovField, truncField_eq hR ht
      ((norm_fst_le _).trans (hyR t ht))]
  rwa [heq] at this

/-- Existence of a global solution of the characteristic equation through any point. -/
theorem exists_vlasov_solution (hf : IsClassicalVPSolution ω f) (s : ℝ) (z : Phase) :
    ∃ y : ℝ → Phase, y s = z ∧ ∀ t, HasDerivAt y (vlasovField (selfField ω f) t (y t)) t := by
  choose Y hY0 hY using fun n : ℕ => exists_truncated_solution hf (Nat.cast_nonneg n) s z
  let N : ℝ → ℕ := fun t : ℝ => ⌈max |t| |s|⌉₊ + 1
  have hN1 : ∀ t, |t| < N t := fun t => by
    have := Nat.le_ceil (max |t| |s|)
    have h2 : |t| ≤ max |t| |s| := le_max_left _ _
    simp only [N]; push_cast; linarith
  have hN2 : ∀ t, |s| ≤ N t := fun t => by
    have := Nat.le_ceil (max |t| |s|)
    have h2 : |s| ≤ max |t| |s| := le_max_right _ _
    simp only [N]; push_cast; linarith
  have hsol : ∀ n : ℕ, |s| ≤ n → ∀ t : ℝ, |t| ≤ n →
      HasDerivAt (Y n) (vlasovField (selfField ω f) t (Y n t)) t := fun n hn t ht =>
    hY n hn t (abs_le.1 ht)
  have hglue : ∀ n m : ℕ, |s| ≤ n → |s| ≤ m → ∀ t : ℝ, |t| ≤ n → |t| ≤ m → Y n t = Y m t := by
    have key : ∀ n m : ℕ, |s| ≤ n → n ≤ m → ∀ t : ℝ, |t| ≤ n → Y n t = Y m t := by
      intro n m hn hnm t ht
      have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have := vlasov_solutions_eq_Icc hf (γ₁ := Y n) (γ₂ := Y m) (c := -(n : ℝ)) (d := n) (a := s)
        (fun r hr => hsol n hn r (abs_le.2 hr))
        (fun r hr => hsol m (hn.trans hnm') r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩))
        (abs_le.1 hn) (by rw [hY0, hY0]) t (abs_le.1 ht)
      exact this
    intro n m hn hm t htn htm
    rcases le_total n m with h | h
    · exact key n m hn h t htn
    · exact (key m n hm h t htm).symm
  refine ⟨fun t : ℝ => Y (N t) t, hY0 _, fun t₀ : ℝ => ?_⟩
  have hnhds : ∀ᶠ u : ℝ in nhds t₀, |u| < N t₀ := by
    have : IsOpen {u : ℝ | |u| < N t₀} := isOpen_lt continuous_abs continuous_const
    exact this.mem_nhds (hN1 t₀)
  have hev : (fun t => Y (N t) t) =ᶠ[nhds t₀] Y (N t₀) := by
    filter_upwards [hnhds] with u hu
    exact hglue _ _ (hN2 u) (hN2 t₀) u (hN1 u).le hu.le
  exact ((hsol (N t₀) (hN2 t₀) t₀ (hN1 t₀).le).congr_of_eventuallyEq hev).congr_deriv
    (by rw [hev.eq_of_nhds])

end Existence

section Continuity

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- Lipschitz dependence of the characteristic flow on `(s, z)`, locally uniformly in the data. -/
theorem IsVlasovCharacteristic.dist_le_stab (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (h : IsVlasovCharacteristic ω f φ) {T ρ : ℝ} (hT : 0 ≤ T)
    (hρ : 0 ≤ ρ) : ∃ M : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ∀ s' ∈ Icc (-T) T,
      ∀ z z' : Phase, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      dist (φ t s z) (φ t s' z') ≤ M * (dist z z' + |s - s'|) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound T
  set Rad : ℝ := vlasovRadius T C ρ with hRad
  have hRad0 : 0 ≤ Rad := by
    rw [hRad, vlasovRadius]; positivity
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOn T Rad
  refine ⟨Real.exp (max 1 L * (2 * T)) * (Rad + C + 1), fun t ht s hs s' hs' z z' hz hz' => ?_⟩
  have hbound : ∀ (σ : ℝ) (w : Phase), σ ∈ Icc (-T) T → ‖w‖ ≤ ρ → ∀ r ∈ Icc (-T) T,
      ‖φ r σ w‖ ≤ Rad := fun σ w hσ hw r hr =>
    norm_le_vlasovRadius (γ := fun r => φ r σ w)
      (g := fun r => selfField ω f r (φ r σ w).1) hT hC0 (fun r _ => h.deriv σ w r)
      (fun r hr => hC r hr _) hσ hr (by simpa [h.self] using hw)
  have hF := fun r (hr : r ∈ Icc (-T) T) => lipschitzOnWith_vlasovField (hL r hr)
  have key := dist_le_of_solutions_Icc (F := vlasovField (selfField ω f))
    (S := closedBall (0 : Phase) Rad) (K := max 1 L) (c := -T) (d := T) hF
    (f := fun r => φ r s z) (g := fun r => φ r s' z')
    (fun r _ => h.deriv s z r) (fun r hr => by simpa using hbound s z hs hz r hr)
    (fun r _ => h.deriv s' z' r) (fun r hr => by simpa using hbound s' z' hs' hz' r hr)
    hs' ht
  have hsp : dist (φ s' s z) z ≤ (Rad + C) * |s' - s| := by
    have := norm_sub_le_of_vlasov (γ := fun r => φ r s z)
      (g := fun r => selfField ω f r (φ r s z).1) (T := T) (C := C) (R := Rad) hC0 hRad0
      (fun r _ => h.deriv s z r) (fun r hr => hC r hr _) (fun r hr => hbound s z hs hz r hr) hs hs'
    simpa [dist_eq_norm, h.self] using this
  have h0 : dist (φ s' s z) (φ s' s' z') ≤ (Rad + C) * |s - s'| + dist z z' := by
    rw [h.self, abs_sub_comm]
    calc _ ≤ dist (φ s' s z) z + dist z z' := dist_triangle _ _ _
      _ ≤ _ := by linarith
  have hE : Real.exp (max 1 L * |t - s'|) ≤ Real.exp (max 1 L * (2 * T)) := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs'.1, hs'.2]
  have hd0 : 0 ≤ dist z z' + |s - s'| := by positivity
  have hE0 := Real.exp_pos (max 1 L * (2 * T))
  calc dist (φ t s z) (φ t s' z') ≤ dist (φ s' s z) (φ s' s' z') * Real.exp (max 1 L * |t - s'|) := key
    _ ≤ ((Rad + C) * |s - s'| + dist z z') * Real.exp (max 1 L * (2 * T)) := by
        gcongr
    _ ≤ (Rad + C + 1) * (dist z z' + |s - s'|) * Real.exp (max 1 L * (2 * T)) := by
        gcongr
        nlinarith [abs_nonneg (s - s'), dist_nonneg (x := z) (y := z')]
    _ = _ := by ring

/-- Joint continuity of the characteristic flow in `(s, t, z)` (A.I4.1). -/
theorem IsVlasovCharacteristic.continuous_aux (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (h : IsVlasovCharacteristic ω f φ) :
    Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, s₀, z₀⟩
  set T : ℝ := |t₀| + |s₀| + 1 with hT
  set ρ : ℝ := ‖z₀‖ + 1 with hρ
  have hT0 : 0 ≤ T := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨M, hM⟩ := h.dist_le_stab hf hT0 hρ0
  have hct : ∀ s z, Continuous fun r => φ r s z := fun s z =>
    continuous_iff_continuousAt.2 fun r => (h.deriv s z r).continuousAt
  have hev : ∀ᶠ p in nhds (t₀, s₀, z₀), p.1 ∈ Icc (-T) T ∧ p.2.1 ∈ Icc (-T) T ∧ ‖p.2.2‖ ≤ ρ := by
    have h1 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (t₀, s₀, z₀), |p.1| < T := by
      have : IsOpen {p : ℝ × ℝ × Phase | |p.1| < T} :=
        isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith [abs_nonneg s₀])
    have h2 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (t₀, s₀, z₀), |p.2.1| < T := by
      have : IsOpen {p : ℝ × ℝ × Phase | |p.2.1| < T} :=
        isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith [abs_nonneg t₀])
    have h3 : ∀ᶠ p : ℝ × ℝ × Phase in nhds (t₀, s₀, z₀), ‖p.2.2‖ < ρ := by
      have : IsOpen {p : ℝ × ℝ × Phase | ‖p.2.2‖ < ρ} :=
        isOpen_lt (by fun_prop) continuous_const
      exact this.mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    filter_upwards [h1, h2, h3] with p a b c
    exact ⟨abs_le.1 a.le, abs_le.1 b.le, c.le⟩
  have hg : Continuous fun p : ℝ × ℝ × Phase =>
      M * (dist p.2.2 z₀ + |p.2.1 - s₀|) + dist (φ p.1 s₀ z₀) (φ t₀ s₀ z₀) := by
    have := hct s₀ z₀
    fun_prop
  have hg0 : Filter.Tendsto (fun p : ℝ × ℝ × Phase =>
      M * (dist p.2.2 z₀ + |p.2.1 - s₀|) + dist (φ p.1 s₀ z₀) (φ t₀ s₀ z₀))
      (nhds (t₀, s₀, z₀)) (nhds 0) := by
    have := hg.continuousAt (x := (t₀, s₀, z₀)).tendsto
    simpa using this
  rw [ContinuousAt]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    ?_ hg0)
  filter_upwards [hev] with p hp
  obtain ⟨t, s, z⟩ := p
  obtain ⟨ht, hs, hz⟩ := hp
  have h1 := hM t ht s hs s₀ ⟨by linarith [abs_nonneg t₀, neg_abs_le s₀], by linarith [abs_nonneg t₀, le_abs_self s₀]⟩
    z z₀ hz (by linarith [norm_nonneg z₀])
  have h2 := dist_triangle (φ t s z) (φ t s₀ z₀) (φ t₀ s₀ z₀)
  simp only
  linarith

end Continuity

/-- Existence of the characteristic flow of a classical solution (A.I4.1). -/
theorem exists_vlasovCharacteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) : ∃ φ, IsVlasovCharacteristic ω f φ := by
  choose y hy0 hy using fun (s : ℝ) (z : Phase) => exists_vlasov_solution hf s z
  exact ⟨fun t s z => y s z t, ⟨fun t z => hy0 t z, fun t z s => hy t z s⟩⟩

/-- Uniqueness of the characteristic flow (A.I4.1; classical Picard--Lindelöf, the field being locally Lipschitz in `z`). -/
theorem IsVlasovCharacteristic.unique {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ φ' : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (h' : IsVlasovCharacteristic ω f φ') : φ = φ' :=
  IsVlasovCharacteristic.unique_aux hf h h'

/-- Group law `φ_{s,t} ∘ φ_{t,r} = φ_{s,r}` (A.I4.1). -/
theorem IsVlasovCharacteristic.comp {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t r : ℝ) (z : Phase) :
    φ s t (φ t r z) = φ s r z :=
  IsVlasovCharacteristic.comp_aux hf h s t r z

/-- Joint continuity of the characteristic flow in `(s, t, z)` (A.I4.1). -/
theorem IsVlasovCharacteristic.continuous {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) :
    Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) :=
  IsVlasovCharacteristic.continuous_aux hf h

end CoulombCutoff
