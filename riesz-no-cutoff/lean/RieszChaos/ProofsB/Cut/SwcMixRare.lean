module

public import RieszChaos.ProofsB.Cut.SwcRare
public import RieszChaos.ProofsB.Cut.MixMarkedTail
public import RieszChaos.ProofsB.Cut.RowCases
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.PathGood
public import RieszChaos.ProofsB.Cut.SwcMixCrudeMoment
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
theorem cut_swc_mix_rare (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hg : cut_mix_good_at D)
    (hscore : ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ∀ z, ‖D.a N t z‖ ≤ L*(N:ℝ))
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, ∀ i j : Fin N, ∀ e : Fin N × Bool,
      ∀ u ∈ Icc 0 (signH D.row N),
      (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ, ENNReal.ofReal (cut_swc_edge D n s i j e u Z)
        ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (signm D.row N / signB D.row N) *
          (signA D.row N)^(-2+(D.row.d : ℝ)) * (N : ℝ)^(-p)) := by
  obtain ⟨A,hA,H⟩ := cut_swc_rare_edge D
  obtain ⟨L,hL,hLsym⟩ := hscore
  obtain ⟨E,hE,hEfield⟩ := (cut_path_trial D).field_boundedLipschitz.bounded
  obtain ⟨M,P,hM,hMom⟩ := cut_swc_mix_crude_moment D hm
  refine ⟨A*(2*L)*(1+E)*M^(3/4:ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_scale_small D.row D.hrow,
    cut_mix_marked_tail_probability D hm hg hδ (3*P+4*(p+1)),hLsym] with N hN hsmall HP HL
  intro s hs n i j e u hu
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let U := (cut_tri_good_marks D s N δ)ᶜ
  let μ := productLaw (D.F N) s N
  have hGood := cut_path_good_meas D.hα (cut_path_trial D) D.hχ D.hrow D.flow hs N
  have hMark : MeasurableSet {Z : Config N | ∀ k, japaneseBracket (Z k) < (N:ℝ)^δ} := by
    have hj : Continuous fun z : Phase => japaneseBracket z := by unfold japaneseBracket phaseNormSq; fun_prop
    have he : {Z : Config N | ∀ k, japaneseBracket (Z k) < (N:ℝ)^δ} =
        ⋂ k : Fin N, {Z : Config N | japaneseBracket (Z k) < (N:ℝ)^δ} := by ext Z; simp
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_lt (hj.measurable.comp (measurable_pi_apply k)) measurable_const
  have hU : MeasurableSet U := (hGood.inter hMark).compl
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hprob : μ.real U ≤ (N : ℝ)^(-(3*P+4*(p+1))) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hNpos.le _) (HP s hs)
  have hsym (Z : Config N) (_hZ : Z ∈ U) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ 2*L*(N:ℝ) := by
    intro zi zj
    have ht := flowClamp_mem D.hT (s+u)
    exact (norm_sub_le _ _).trans (by linarith only [HL _ ht zi,HL _ ht zj])
  have hMom' : (∫⁻ Z, ENNReal.ofReal ((crudeH D.α Z)^(4/3:ℝ)) ∂μ) ≤
      ENNReal.ofReal (M*(N : ℝ)^P) := by
    exact (hMom N hN s hs).1
  refine (H n N hN hsmall.1 s hs' i j e hu.1 U hU (2*L*(N:ℝ)) E (M*(N : ℝ)^P)
    ((N : ℝ)^(-(3*P+4*(p+1)))) (by positivity) hE (by positivity) (by positivity)
    (fun x => hEfield s hs' (x,0)) hsym measurable_crudeH hprob hMom').trans_eq ?_
  congr 1
  rw [Real.mul_rpow hM (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
    ← Real.rpow_mul hNpos.le]
  have hpow : (N:ℝ) * ((N : ℝ)^(P*(3/4:ℝ)) * (N : ℝ)^(-(3*P+4*(p+1))*(1/4:ℝ))) =
      (N : ℝ)^(-p) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hNpos,← Real.rpow_add hNpos]
    congr 1
    ring
  linear_combination
    (A*(2*L)*(1+E)*(signm D.row N / signB D.row N) *
      (signA D.row N)^(-2+(D.row.d : ℝ)) * M^(3/4:ℝ)) * hpow

end RieszChaos.ProofsB
