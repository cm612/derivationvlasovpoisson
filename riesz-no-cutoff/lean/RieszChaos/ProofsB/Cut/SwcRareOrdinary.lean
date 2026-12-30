module

public import RieszChaos.ProofsB.Cut.SwcRare
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.S11.GoodComplement.Moments
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment
public import RieszChaos.ProofsB.S11DetForce02
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Arbitrary power saving for the ordinary edge on the union of the
one-row prediction failure and the event of a large marked phase. -/
theorem cut_swc_rare_ordinary (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g)
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, ∀ i j : Fin N, ∀ e : Fin N × Bool,
      ∀ u ∈ Icc 0 (signH D.row N),
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ, ENNReal.ofReal (cut_swc_edge D n s i j e u Z)
        ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (signm D.row N / signB D.row N) *
          (signA D.row N)^(-2+(D.row.d : ℝ)) * (N : ℝ)^(-p)) := by
  obtain ⟨A,hA,H⟩ := cut_swc_rare_edge D
  obtain ⟨L,hL,hLsym⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨E,hE,hEfield⟩ := indd_field_bound_uniform D.hα hf D.frame
  obtain ⟨M,P,hM,hMom⟩ := exists_productLaw_crudeH_rpow43_le hf D.hα
    (by linarith [predictionRow_d_nonneg D.hrow,D.hd])
  refine ⟨A*(2*L)*(1+E)*M^(3/4:ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_scale_small D.row D.hrow,
    cut_tri_ordinary_tail_probability D hf hF hδ (3*P+4*p)] with N hN hsmall HP
  intro s hs n i j e u hu
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let U := (cut_tri_good_marks D s N δ)ᶜ
  let μ := productLaw (D.F N) s N
  have hU : MeasurableSet U := (cut_tri_good_marks_measurable D hf s hs N δ).compl
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hprob : μ.real U ≤ (N : ℝ)^(-(3*P+4*p)) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hNpos.le _) (HP s hs)
  have hsym (Z : Config N) (_hZ : Z ∈ U) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ 2*L := by
    intro zi zj
    rw [ha N]
    have ht := flowClamp_mem D.hT (s+u)
    exact (norm_sub_le _ _).trans (by linarith only [hLsym _ ht zi,hLsym _ ht zj])
  have hMom' : (∫⁻ Z, ENNReal.ofReal ((crudeH D.α Z)^(4/3:ℝ)) ∂μ) ≤
      ENNReal.ofReal (M*(N : ℝ)^P) := by
    simpa [μ,hF N] using (hMom s hs N hN).1
  refine (H n N hN hsmall.1 s hs' i j e hu.1 U hU (2*L) E (M*(N : ℝ)^P)
    ((N : ℝ)^(-(3*P+4*p))) (by positivity) hE (by positivity) (by positivity)
    (hEfield s hs') hsym measurable_crudeH hprob hMom').trans_eq ?_
  congr 1
  rw [Real.mul_rpow hM (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
    ← Real.rpow_mul hNpos.le]
  have hpow : (N : ℝ)^(P*(3/4:ℝ)) * (N : ℝ)^(-(3*P+4*p)*(1/4:ℝ)) =
      (N : ℝ)^(-p) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  linear_combination
    (A*(2*L)*(1+E)*(signm D.row N / signB D.row N) *
      (signA D.row N)^(-2+(D.row.d : ℝ)) * M^(3/4:ℝ)) * hpow

end RieszChaos.ProofsB
