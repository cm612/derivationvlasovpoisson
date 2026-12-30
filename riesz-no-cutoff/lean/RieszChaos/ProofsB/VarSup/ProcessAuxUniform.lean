module

public import RieszChaos.ProofsB.VarSup.ProcessAuxRow

/-! # Uniform removal of a near-field cutoff (TeX 648–666) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- A positive gain in the singularity exponent controls the error inside
a shrinking ball. The estimate holds also on the diagonal. -/
theorem varSup_riesz_gain {γ β d : ℝ} (h : γ < β) (hd : 0 < d) {x : Pos} (hx : ‖x‖ ≤ d) :
    ‖rieszKernel γ x‖ ≤ d ^ (β - γ) * ‖rieszKernel β x‖ := by
  by_cases hz : x = 0
  · simp [hz,rieszKernel_zero]
  rw [norm_rieszKernel γ hz,norm_rieszKernel β hz]
  have hp := norm_pos_iff.mpr hz
  calc
    _ = ‖x‖ ^ (β - γ) * ‖x‖ ^ (-β) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le hx (sub_nonneg.mpr h.le)) (by positivity)

/-- This estimate works for scalar and operator-valued convolutions. The
approximants and the limit need only satisfy the same integrable majorant
and agree outside twice the cutoff radius. -/
theorem varSup_aux_uniform {γ : ℝ} (hf : BaseProfile α T f)
    (hγ : IsRieszExponent γ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0))
    {G : ℕ → Pos → Phase → E} {F : Pos → Phase → E}
    (hg : ∀ n x, AEStronglyMeasurable (G n x) (vlasovMeasure f s))
    (hm : ∀ x, AEStronglyMeasurable (F x) (vlasovMeasure f s))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n x (y : Phase), ‖G n x y‖ ≤ C * ‖rieszKernel γ (y.1 - x)‖)
    (ha : ∀ x (y : Phase), ‖F x y‖ ≤ C * ‖rieszKernel γ (y.1 - x)‖)
    (he : ∀ n x (y : Phase), 2 * R n < ‖y.1 - x‖ → G n x y = F x y) :
    TendstoUniformly (fun n x => ∫ y, G n x y ∂vlasovMeasure f s)
      (fun x => ∫ y, F x y ∂vlasovMeasure f s) atTop := by
  obtain ⟨β,hb₁,hb₂⟩ := exists_between hγ.2
  have hβ : IsRieszExponent β := ⟨hγ.1.trans hb₁,hb₂⟩
  obtain ⟨M,hM,hk⟩ := varSup_aux_row hf hβ
  obtain ⟨_,_,hgk⟩ := varSup_aux_row hf hγ
  let a (n : ℕ) := (2*C) * ((2 * R n) ^ (β - γ))
  have hd := sub_pos.mpr hb₁
  have ht : Tendsto (fun n => a n * M) atTop (𝓝 0) := by
    have h := ((hr.const_mul 2).rpow_const (p := β - γ) (Or.inr hd.le))
    simpa [a, Real.zero_rpow hd.ne'] using (h.const_mul (2*C)).mul_const M
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro x
  have hp := hR n
  have ha0 : 0 ≤ a n := by unfold a; positivity
  have hi := (hgk s hs x).1.const_mul C
  have hf' := hi.mono' (hm x) (ae_of_all _ (ha x))
  have hg' := hi.mono' (hg n x) (ae_of_all _ (hb n x))
  rw [dist_eq_norm,← integral_sub hf' hg']
  refine lt_of_le_of_lt ?_ hn
  have hi' := (hk s hs x).1.const_mul (a n)
  refine (norm_integral_le_of_norm_le hi' (ae_of_all _ fun y => ?_)).trans ?_
  · by_cases hy : 2 * R n < ‖y.1 - x‖
    · rw [he n x y hy, sub_self,norm_zero]
      exact mul_nonneg ha0 (norm_nonneg _)
    have hw := varSup_riesz_gain hb₁ (by positivity : 0 < 2 * R n) (not_lt.mp hy)
    calc
      _ ≤ _ := (norm_sub_le (F x y) (G n x y)).trans (add_le_add (ha x y) (hb n x y))
      _ = 2*C * ‖rieszKernel γ (y.1 - x)‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*C)).trans_eq
        (mul_assoc _ _ _).symm
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hk s hs x).2 ha0

end RieszChaos.ProofsB
