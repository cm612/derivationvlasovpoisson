module

public import RieszChaos.ProofsB.Cut.AsmRefClipIdentity
public import RieszChaos.ProofsB.Cut.AsmLateNorm

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

/-- Absolute weighted tail of the characteristic edges beyond a relative
speed cutoff. This is the tail input for the integrated reference visit. -/
noncomputable def cut_asm_ref_tail_weight (D : CutTrial) (n N : ℕ) (s R : ℝ)
    (i j : Fin N) (u : ℝ) (Z : Config N) :=
  |cut_raw D n N s i j u Z| * cut_asm_visit_clip_tail D s R i j Z

/-- A joint measurable representative for the late reference remainder,
which may use the smooth extension of the deterministic time gate. -/
def cut_asm_ref_remainder_meas_at (D : CutTrial) : Prop :=
  ∀ n N s R, 1 ≤ N → s ∈ profileTimeInterval D.T → ∀ i j : Fin N,
    ∃ J : ℝ × Config N → ℝ, Measurable J ∧
      ∀ u ∈ Ioc (20*signm D.row N) (signH D.row N), ∀ Z,
        J (u,Z) = cut_asm_reference_remainder D n s R i j u Z

set_option maxHeartbeats 700000 in
/-- The late remainder is estimated at the original normalization by
the exact E4 cost and the absolute weighted edge tails. -/
theorem cut_asm_ref_remainder_norm (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    (hmJ : cut_asm_ref_remainder_meas_at D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N s R, 2 ≤ N → s ∈ profileTimeInterval D.T → 0 ≤ R →
      let h := signH D.row N
      let m := signm D.row N
      let l := 20*m
      let μ := productLaw (D.F N) s N
      let ν := volume.restrict (Ioc l h)
      let K (i j : Fin N) (u : ℝ) (Z : Config N) :=
        |cut_raw D n N s i j u Z| *
          cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
      let T := cut_asm_ref_tail_weight D n N s R
      l ≤ h →
      (∀ i j : Fin N, i < j → Integrable (Function.uncurry (K i j)) (ν.prod μ) ∧
        Integrable (Function.uncurry (T i j)) (ν.prod μ)) →
      (B₄ BT : ℝ) →
      ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, K i j u Z ∂μ) ≤ B₄ →
      ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, T i j u Z ∂μ) ≤ BT →
      let Remainder := fun Z => ((N:ℝ)*m)⁻¹*∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, cut_asm_reference_remainder D n s R i j u Z
      Integrable Remainder μ ∧ configL1Norm (D.F N) s Remainder ≤ C*(1+R)*B₄+BT := by
  obtain ⟨C,hC,H⟩ := cut_asm_ref_visit_clip_error D hg
  refine ⟨C,hC,?_⟩
  intro n N s R hN hs hR h m l μ ν K T hlh hI B₄ BT H₄ HT J
  let Q := cut_asm_reference_remainder D n (N := N) s R
  let ξ := C*(1+R)
  have hξ : 0 ≤ ξ := by unfold ξ; positivity
  have hN₀ : 1 ≤ N := by omega
  have hm : 0 < m := signm_pos D.row hN₀
  have hh : 0 < h := signH_pos D.row hN₀
  have hl : 0 ≤ l := mul_nonneg (by norm_num) hm.le
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN₀ s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hu : ∀ᵐ u ∂ν, u ∈ Ioc l h := ae_restrict_mem measurableSet_Ioc
  have hp := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu
  have hQb (i j : Fin N) (u : ℝ) (hu : u ∈ Ioc l h) (Z : Config N) :
      |Q i j u Z| ≤ ξ*K i j u Z+T i j u Z := by
    have hu₀ : 0 ≤ u := (lt_of_le_of_lt hl hu.1).le
    obtain ⟨hw₀,hw₁⟩ := cut_asm_taper_bounds hh ⟨hu₀,hu.2⟩
    unfold Q cut_asm_reference_remainder
    rw [abs_mul,abs_of_nonneg hw₀]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw₁).trans ?_
    exact (H N hN s hs R hR i j Z n u hu₀).trans_eq (by unfold ξ K T cut_asm_ref_tail_weight; ring)
  let O (i j : Fin N) (p : ℝ × Config N) := ξ*K i j p.1 p.2+T i j p.1 p.2
  have hO (i j : Fin N) (hij : i < j) : Integrable (O i j) (ν.prod μ) :=
    ((hI i j hij).1.const_mul ξ).add (hI i j hij).2
  have hQ (i j : Fin N) (hij : i < j) : Integrable (Function.uncurry (Q i j)) (ν.prod μ) := by
    obtain ⟨J',hJ',hEq⟩ := hmJ n N s R hN₀ hs i j
    have hSame : J' =ᵐ[ν.prod μ] Function.uncurry (Q i j) :=
      hp.mono fun p hpu => hEq p.1 hpu p.2
    refine ((hO i j hij).mono' hJ'.aestronglyMeasurable ?_).congr hSame
    filter_upwards [hp,hSame] with p hpu he
    rw [he,Real.norm_eq_abs]
    exact hQb i j p.1 hpu p.2
  have hpair (i j : Fin N) (hij : i < j) :
      (∫ u in l..h, ∫ Z, |Q i j u Z| ∂μ) ≤
        ξ*(∫ u in l..h, ∫ Z, K i j u Z ∂μ)+(∫ u in l..h, ∫ Z, T i j u Z ∂μ) := by
    simp_rw [intervalIntegral.integral_of_le hlh]
    calc
      _ = ∫ p, |Q i j p.1 p.2| ∂(ν.prod μ) := (integral_prod _ (hQ i j hij).abs).symm
      _ ≤ ∫ p, O i j p ∂(ν.prod μ) :=
        integral_mono_ae (hQ i j hij).abs (hO i j hij) (hp.mono fun p hpu => hQb i j p.1 hpu p.2)
      _ = ξ*(∫ p, K i j p.1 p.2 ∂(ν.prod μ)) + (∫ p, T i j p.1 p.2 ∂(ν.prod μ)) := by
        have hk := (hI i j hij).1
        have ht := (hI i j hij).2
        exact (integral_add (hk.const_mul ξ) ht).trans (by rw [integral_const_mul]; rfl)
      _ = _ := congrArg₂ (fun x y => ξ*x+y)
        (integral_prod _ (hI i j hij).1) (integral_prod _ (hI i j hij).2)
  constructor
  · change Integrable (fun Z => ((N:ℝ)*m)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in l..h, Q i j u Z) μ
    simp_rw [intervalIntegral.integral_of_le hlh]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (hQ i j (Finset.mem_filter.mp hj).2).integral_prod_right).const_mul _
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcoef : ((N:ℝ)*m)⁻¹ = m⁻¹*(N:ℝ)⁻¹ := by field_simp [hn,hm.ne']
  have h₀ := mul_le_mul_of_nonneg_left (cut_asm_late_l1 hlh Q hQ) (inv_nonneg.mpr hm.le)
  unfold configL1Norm
  calc
    _ = m⁻¹ * (∫ Z, |(N:ℝ)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u in l..h, Q i j u Z)| ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun Z => by dsimp [J]; rw [hcoef,mul_assoc,abs_mul,abs_of_nonneg (inv_nonneg.mpr hm.le)]
    _ ≤ ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u in l..h, ∫ Z, |Q i j u Z| ∂μ) := by
      rw [hcoef,mul_assoc]
      exact h₀
    _ ≤ ((N:ℝ)*m)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        (ξ*(∫ u in l..h, ∫ Z, K i j u Z ∂μ) + (∫ u in l..h, ∫ Z, T i j u Z ∂μ))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_filter.mp hj).2) (by positivity)
    _ ≤ _ := by
      let q := ((N:ℝ)*m)⁻¹
      let K₀ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in l..h, ∫ Z, K i j u Z ∂μ
      let T₀ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in l..h, ∫ Z, T i j u Z ∂μ
      calc
        _ = ξ*(q*K₀)+q*T₀ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change q*(ξ*K₀+T₀) = _
          ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left H₄ hξ) HT

end RieszChaos.ProofsB
