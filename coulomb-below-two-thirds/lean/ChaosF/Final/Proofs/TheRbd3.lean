module

public import ChaosF.Final.Proofs.TheRbd2
public import ChaosF.Final.Proofs.TheRbd4
public import ChaosF.Final.Proofs.TheJta
public import ChaosF.Final.Proofs.TheJtc

/-! # `tsc_R` bounds, part 3: the integral term (R1) and the assembly helpers

`trb_iter_add`, `trb_iter_sub`, `trb_iter_smul`: derivative norms of sums, differences and scalar multiples.
`trb_assemble`: from `C^3` bounds of `A`, `B₁`, `B₂`, `B₃`, the map `A + γ • (B₁ - B₂ - B₃)` is `C^3` with bounded
derivatives of order `≤ 3`.
`trb_F`: the integrand `F_{t,s}(w) = ⟨∂_s E(s, X_{s,t} w), D_w X_{s,t}(w) ·⟩` of the integral term of `tsc_scoT`.
`trb_F_jet`: joint regularity and `t`-uniform bounds of `F` (from the jets `tjt_F_jet` of `TheJtc`, proved in this file).
`trb_R1_bound` (R1): the integral term is `C^3` with bounded derivatives, from `trb_F_jet` and `trb_intU`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Norm of the derivative of a sum (order `j ≤ 3`). -/
theorem trb_iter_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : E) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun u => f u + g u) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := by
  have hf' : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have hg' : ContDiffAt ℝ j g x := (hg.of_le (by exact_mod_cast hj)).contDiffAt
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (f := f) (g := g) (x := x) hf' hg'
  rw [show (fun u => f u + g u) = f + g from rfl, h]
  exact norm_add_le _ _

/-- Norm of the derivative of a difference (order `j ≤ 3`). -/
theorem trb_iter_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : E) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun u => f u - g u) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := by
  have hf' : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have hg' : ContDiffAt ℝ j g x := (hg.of_le (by exact_mod_cast hj)).contDiffAt
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (f := f) (g := g) (x := x) hf' hg'
  rw [show (fun u => f u - g u) = f - g from rfl, h]
  exact norm_sub_le _ _

/-- Norm of the derivative of a scalar multiple (order `j ≤ 3`). -/
theorem trb_iter_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (c : ℝ) (hf : ContDiff ℝ 3 f) (x : E) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun u => c • f u) x‖ = |c| * ‖iteratedFDeriv ℝ j f x‖ := by
  have hf' : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hf', norm_smul, Real.norm_eq_abs]

/-- Assembly: `A + γ • (B₁ - B₂ - B₃)` is `C^3` with bounded derivatives of order `≤ 3`. -/
theorem trb_assemble {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B₁ B₂ B₃ : E → (E →L[ℝ] ℝ)}
    (γ : ℝ) (hA : ContDiff ℝ 3 A) (h₁ : ContDiff ℝ 3 B₁) (h₂ : ContDiff ℝ 3 B₂) (h₃ : ContDiff ℝ 3 B₃)
    {CA C₁ C₂ C₃ : ℝ}
    (bA : ∀ w : E, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j A w‖ ≤ CA)
    (b₁ : ∀ w : E, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B₁ w‖ ≤ C₁)
    (b₂ : ∀ w : E, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B₂ w‖ ≤ C₂)
    (b₃ : ∀ w : E, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B₃ w‖ ≤ C₃) :
    ContDiff ℝ 3 (fun w => A w + γ • (B₁ w - B₂ w - B₃ w)) ∧
      ∀ w : E, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => A w + γ • (B₁ w - B₂ w - B₃ w)) w‖ ≤
        |CA| + |γ| * (|C₁| + |C₂| + |C₃|) := by
  have hs12 : ContDiff ℝ 3 (fun w => B₁ w - B₂ w) := h₁.sub h₂
  have hsub : ContDiff ℝ 3 (fun w => B₁ w - B₂ w - B₃ w) := hs12.sub h₃
  have hsm : ContDiff ℝ 3 (fun w => γ • (B₁ w - B₂ w - B₃ w)) := hsub.const_smul γ
  refine ⟨hA.add hsm, fun w j hj => ?_⟩
  have e1 := trb_iter_add hA hsm w hj
  have e2 := trb_iter_smul γ hsub w hj
  have e3 := trb_iter_sub hs12 h₃ w hj
  have e4 := trb_iter_sub h₁ h₂ w hj
  have hA' : ‖iteratedFDeriv ℝ j A w‖ ≤ |CA| := (bA w j hj).trans (le_abs_self _)
  have hB1 : ‖iteratedFDeriv ℝ j B₁ w‖ ≤ |C₁| := (b₁ w j hj).trans (le_abs_self _)
  have hB2 : ‖iteratedFDeriv ℝ j B₂ w‖ ≤ |C₂| := (b₂ w j hj).trans (le_abs_self _)
  have hB3 : ‖iteratedFDeriv ℝ j B₃ w‖ ≤ |C₃| := (b₃ w j hj).trans (le_abs_self _)
  have hsum : ‖iteratedFDeriv ℝ j (fun u => B₁ u - B₂ u - B₃ u) w‖ ≤ |C₁| + |C₂| + |C₃| := by
    have := e3
    have := e4
    linarith
  have hm := mul_le_mul_of_nonneg_left hsum (abs_nonneg γ)
  linarith

/-- The integrand of the integral term of `tsc_scoT`: `F_{t,s}(w) = ⟨∂_s E(s, X_{s,t} w), D_w X_{s,t}(w) ·⟩`. -/
noncomputable def trb_F (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t s : ℝ) (w : Phase) :
    Phase →L[ℝ] ℝ :=
  (innerSL ℝ (deriv (fun r : ℝ => E f r (φ s t w).1) s) : Pos →L[ℝ] ℝ).comp
    (fderiv ℝ (fun u : Phase => (φ s t u).1) w)

/-- The clamp of a real number to `[-1, 2]`. -/
theorem tjt_clamp_mem (s : ℝ) : max (-1 : ℝ) (min 2 s) ∈ Icc (-1 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem tjt_clamp_eq {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) : max (-1 : ℝ) (min 2 s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The integrand `trb_F` written as the jet function of `tjt_F_jet` at an index `q` with `q.1 = s`, `q.2 = t`. -/
theorem tjt_trbF_index {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (G : ℝ × Pos → Pos)
    (hGid : ∀ s ∈ Icc (-1 / 2 : ℝ) (3 / 2), ∀ x : Pos, G (s, x) = deriv (fun r => E f r x) s)
    (q : TI × TI) (s t : ℝ) (hq1 : (q.1 : ℝ) = s) (hq2 : (q.2 : ℝ) = t) (hsW : s ∈ Icc (-1 / 2 : ℝ) (3 / 2)) :
    trb_F f φ t s = fun w : Phase =>
      (innerSL ℝ (G ((q.1 : ℝ), (φ q.1 q.2 w).1))).comp (fderiv ℝ (fun u : Phase => (φ q.1 q.2 u).1) w) := by
  subst hq1
  subst hq2
  funext w
  simp only [trb_F]
  rw [← hGid _ hsW]

/-- (R1 input, proved below from the jets of `TheJtc`): for `t ∈ paddedWindow 1 (1/2)` and `s ∈ [0,t]`, `w ↦ F_{t,s}(w)` is `C^3`; the joint map
`(s,w) ↦ D^j_w F_{t,s}(w)` (`j ≤ 3`) is continuous on `[0,t] × Phase`; and the `D^j_w F` are bounded uniformly in
`t, s, w`. Plan: `TheRbd3` route via `JetH` of the time derivative `∂_sE` on the compact time interval (`JointB 5`,
`tsc_dE`), composition with `(s, X_{s,t})` (`jet_comp` with a time index in the outer map, which the Part D `jet_comp`
does not provide), `jet_prod` with `innerSL`, and `the_vlasov_flow_jet` for `X` and `DX`. -/
theorem trb_F_jet {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    (∀ t ∈ paddedWindow 1 (1 / 2), ∀ s ∈ uIcc (0 : ℝ) t, ContDiff ℝ 3 (trb_F f φ t s)) ∧
    (∀ t ∈ paddedWindow 1 (1 / 2), ∀ j ≤ 3, ContinuousOn
      (fun p : ℝ × Phase => iteratedFDeriv ℝ j (trb_F f φ t p.1) p.2) (uIcc 0 t ×ˢ univ)) ∧
    (∀ j ≤ 3, ∃ B : ℝ, ∀ t ∈ paddedWindow 1 (1 / 2), ∀ s ∈ uIcc (0 : ℝ) t, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (trb_F f φ t s) z‖ ≤ B) := by
  obtain ⟨G, hGc, ⟨B, hB⟩, hGid⟩ := tjt_cut hS
  have hG3 : ContDiff ℝ 3 G := hGc.of_le (by norm_num)
  have hJ := tjt_F_jet hS hG3 ⟨B, fun j hj => hB j (by omega)⟩
  obtain ⟨hcd, ⟨K, hK⟩, hcont, -⟩ := jet_to_contDiff 3 hJ
  have hB' : ∀ p : ℝ × Pos, ‖G p‖ ≤ B := fun p => by
    have := hB 0 (Nat.zero_le _) p
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨K0, hK0⟩ := tjt_F_zero hS hB'
  have hwin : ∀ t ∈ paddedWindow 1 (1 / 2), ∀ s ∈ uIcc (0 : ℝ) t,
      s ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧ t ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    intro t ht
    have ht2 : -(1 / 2 : ℝ) < t ∧ t < 1 + 1 / 2 := ht
    have ht' : t ∈ Icc (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
    intro s hs
    exact ⟨uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht' hs, ht'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht s hs
    obtain ⟨hsW, htW⟩ := hwin t ht s hs
    have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hsW.1], by linarith [hsW.2]⟩
    have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [htW.1], by linarith [htW.2]⟩
    rw [tjt_trbF_index G hGid (⟨s, hsI⟩, ⟨t, htI⟩) s t rfl rfl hsW]
    exact hcd (⟨s, hsI⟩, ⟨t, htI⟩)
  · intro t ht j hj
    have hΦ : Continuous (fun p : ℝ × Phase =>
        (((⟨max (-1 : ℝ) (min 2 p.1), tjt_clamp_mem p.1⟩ : TI), (⟨max (-1 : ℝ) (min 2 t), tjt_clamp_mem t⟩ : TI)),
          p.2)) :=
      Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_const)
        continuous_snd
    have hc := hcont j hj
    refine ((hc.comp hΦ).continuousOn).congr ?_
    rintro ⟨s, w⟩ ⟨hs, -⟩
    obtain ⟨hsW, htW⟩ := hwin t ht s hs
    have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hsW.1], by linarith [hsW.2]⟩
    have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [htW.1], by linarith [htW.2]⟩
    have hq1 : ((⟨max (-1 : ℝ) (min 2 s), tjt_clamp_mem s⟩ : TI) : ℝ) = s := tjt_clamp_eq hsI
    have hq2 : ((⟨max (-1 : ℝ) (min 2 t), tjt_clamp_mem t⟩ : TI) : ℝ) = t := tjt_clamp_eq htI
    simp only [Function.comp_apply]
    rw [tjt_trbF_index G hGid (⟨max (-1 : ℝ) (min 2 s), tjt_clamp_mem s⟩, ⟨max (-1 : ℝ) (min 2 t), tjt_clamp_mem t⟩) s t hq1 hq2 hsW]
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · refine ⟨K0, fun t ht s hs z => ?_⟩
      obtain ⟨hsW, htW⟩ := hwin t ht s hs
      have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hsW.1], by linarith [hsW.2]⟩
      have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [htW.1], by linarith [htW.2]⟩
      rw [norm_iteratedFDeriv_zero, tjt_trbF_index G hGid (⟨s, hsI⟩, ⟨t, htI⟩) s t rfl rfl hsW]
      exact hK0 _ z
    · refine ⟨|K| + |K0|, fun t ht s hs z => ?_⟩
      obtain ⟨hsW, htW⟩ := hwin t ht s hs
      have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hsW.1], by linarith [hsW.2]⟩
      have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [htW.1], by linarith [htW.2]⟩
      rw [tjt_trbF_index G hGid (⟨s, hsI⟩, ⟨t, htI⟩) s t rfl rfl hsW]
      have h1 := hK (⟨s, hsI⟩, ⟨t, htI⟩) z j hj1 hj
      simp only [unitW, mul_one] at h1
      have h2 := le_abs_self K
      have h3 := abs_nonneg K0
      have h4 := abs_nonneg K
      linarith

/-- R1: the integral term `Θ_t(w) = ∫_0^t F_{t,s}(w) ds` of `tsc_scoT` is `C^3` in `w`, with derivatives of order
`≤ 3` bounded uniformly in `t ∈ paddedWindow 1 (1/2)` and `w` (from `trb_F_jet` and the `t`-uniform `trb_intU`). -/
theorem trb_R1_bound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ C : ℝ, ∀ t ∈ paddedWindow 1 (1 / 2),
      ContDiff ℝ 3 (fun w : Phase => ∫ s in (0 : ℝ)..t, trb_F f φ t s w) ∧
      ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w : Phase => ∫ s in (0 : ℝ)..t, trb_F f φ t s w) w‖ ≤ C := by
  obtain ⟨hC, hJ, hB⟩ := trb_F_jet hS
  have hT : ∀ t ∈ paddedWindow 1 (1 / 2), |t| ≤ 3 / 2 := fun t ht => by
    have ht' : -(1 / 2 : ℝ) < t ∧ t < 1 + 1 / 2 := ht
    rw [abs_le]
    constructor <;> linarith [ht'.1, ht'.2]
  obtain ⟨hcd, hbd⟩ := trb_intU 3 (Phase →L[ℝ] ℝ) (paddedWindow 1 (1 / 2)) (3 / 2) (trb_F f φ) hT
    (fun t ht s hs => hC t ht s hs) (fun t ht j hj => hJ t ht j hj) hB
  choose! B hB' using hbd
  refine ⟨|B 0| + |B 1| + |B 2| + |B 3|, fun t ht => ⟨hcd t ht, fun w j hj => ?_⟩⟩
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have key := hB' j hj t ht w
  rcases hj' with rfl | rfl | rfl | rfl
  · have := le_abs_self (B 0); have := abs_nonneg (B 1); have := abs_nonneg (B 2); have := abs_nonneg (B 3)
    linarith
  · have := le_abs_self (B 1); have := abs_nonneg (B 0); have := abs_nonneg (B 2); have := abs_nonneg (B 3)
    linarith
  · have := le_abs_self (B 2); have := abs_nonneg (B 0); have := abs_nonneg (B 1); have := abs_nonneg (B 3)
    linarith
  · have := le_abs_self (B 3); have := abs_nonneg (B 0); have := abs_nonneg (B 1); have := abs_nonneg (B 2)
    linarith

end ChaosF.Proofs
