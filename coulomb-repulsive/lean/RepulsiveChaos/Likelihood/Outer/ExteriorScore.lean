module
public import RepulsiveChaos.Likelihood.Outer.DistinctProof

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Uniform bound on the centered kernel from the bounded reference score. -/
theorem outer_score_cap {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ x, ‖K x‖ ≤ M) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z z' : Phase) : ‖centredScore f K s z z'‖ ≤ 8*C*M := by
  haveI : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hs).1
  have hscore := (outer_score_spatial_bounds hf hs).2.1
  have hpair (x y : Phase) : ‖pairScore f K s x y‖ ≤ 2*C*M := by
    calc _ ≤ M*(‖score f s x‖+‖score f s y‖) := tp_pairScore_norm_le hKb s x y
      _ ≤ M*(C+C) := mul_le_mul_of_nonneg_left (add_le_add (hscore x) (hscore y)) hM
      _ = _ := by ring
  have hrow (x : Phase) : ‖∫ a, pairScore f K s x a ∂markLaw f s‖ ≤ 2*C*M := by
    have h := norm_integral_le_of_norm_le_const (μ := markLaw f s)
      (Eventually.of_forall fun a => hpair x a)
    simpa using h
  have hcol (y : Phase) : ‖∫ a, pairScore f K s a y ∂markLaw f s‖ ≤ 2*C*M := by
    have h := norm_integral_le_of_norm_le_const (μ := markLaw f s)
      (Eventually.of_forall fun a => hpair a y)
    simpa using h
  have hmean := (centredScore_facts hf K hKc.measurable hKodd ⟨M,hM,hKb⟩ s hs).2.2.1
  unfold centredScore centreKernel
  rw [hmean,add_zero]
  calc _ ≤ ‖pairScore f K s z z' - (∫ a, pairScore f K s z a ∂markLaw f s)‖ +
      ‖∫ a, pairScore f K s a z' ∂markLaw f s‖ := norm_sub_le _ _
    _ ≤ 8*C*M := by
      have h := norm_sub_le (pairScore f K s z z') (∫ a, pairScore f K s z a ∂markLaw f s)
      nlinarith [hpair z z', hrow z,hcol z',mul_nonneg hf.C_pos.le hM]

set_option maxHeartbeats 1000000 in
/-- The score sum with time clamped into the physical interval is jointly continuous. -/
theorem outer_score_joint {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ x, ‖K x‖ ≤ M) (N : ℕ) :
    Continuous (fun q : ℝ × Config N => scoreSum f K (tpClamp T q.1) q.2) := by
  have hc := tp_centredScore_jointCont hf hKc hKodd hKb hM
  have h (i j : Fin N) : Continuous (fun q : ℝ × Config N =>
      centredScore f K (tpClamp T q.1) (q.2 i) (q.2 j)) := by
    rw [← continuousOn_univ]
    let g : ℝ × Config N → ℝ × Phase × Phase := fun q => (tpClamp T q.1,q.2 i,q.2 j)
    have hg : Continuous g := ((tpClamp_continuous T).comp continuous_fst).prodMk
      (((continuous_apply i).comp continuous_snd).prodMk
        ((continuous_apply j).comp continuous_snd))
    exact hc.comp (f := g) hg.continuousOn
      (fun q _ => ⟨stop_padded hf (tpClamp_mem hf.T_pos.le q.1),mem_univ _,mem_univ _⟩)
  unfold scoreSum pairSum
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => h i j)

/-- Crude uniform score-sum cap. -/
theorem outer_score_sum_cap {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : 0 ≤ M)
    (hKb : ∀ x, ‖K x‖ ≤ M) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    |scoreSum f K s Z| ≤ (N:ℝ)^2*(8*C*M) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hq1 : charge N ≤ 1 := by
    unfold charge
    apply inv_le_one_of_one_le₀
    exact_mod_cast hN
  have hcap := outer_score_cap hf hKc hKodd hM hKb hs
  rw [← Real.norm_eq_abs]
  unfold scoreSum pairSum
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hq]
  calc _ ≤ ∑ i : Fin N, ‖∑ j ∈ Finset.univ.filter (fun j => i < j),
        centredScore f K s (Z i) (Z j)‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hq1).trans (norm_sum_le _ _)
    _ ≤ ∑ _i : Fin N, (N:ℝ)*(8*C*M) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => i < j), 8*C*M :=
          Finset.sum_le_sum fun j _ => hcap _ _
        _ ≤ (N:ℝ)*(8*C*M) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by have := hf.C_pos; positivity)
          exact_mod_cast (show (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N from
            (Finset.card_filter_le _ _).trans_eq (by simp))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

/-- Exact linearity of the score sum for bounded continuous odd forces. -/
theorem outer_score_sum_add {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K L : Pos → Pos}
    (hKc : Continuous K) (hLc : Continuous L)
    (hKo : ∀ x, K (-x) = -K x) (hLo : ∀ x, L (-x) = -L x)
    {M P : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hKb : ∀ x, ‖K x‖ ≤ M) (hLb : ∀ x, ‖L x‖ ≤ P)
    {s : ℝ} (hs : s ∈ paddedWindow T pad)
    {N : ℕ} (Z : Config N) :
    scoreSum f (fun x => K x+L x) s Z = scoreSum f K s Z+scoreSum f L s Z := by
  have hKLc : Continuous (fun x => K x+L x) := hKc.add hLc
  have hKLo (x : Pos) : K (-x)+L (-x) = -(K x+L x) := by rw [hKo,hLo,neg_add]
  have hKLb (x : Pos) : ‖K x+L x‖ ≤ M+P := (norm_add_le _ _).trans (add_le_add (hKb _) (hLb _))
  have hF := centredScore_facts hf K hKc.measurable hKo ⟨M,hM,hKb⟩ s hs
  have hG := centredScore_facts hf L hLc.measurable hLo ⟨P,hP,hLb⟩ s hs
  have hH := centredScore_facts hf (fun x => K x+L x) hKLc.measurable hKLo
    ⟨M+P,add_nonneg hM hP,hKLb⟩ s hs
  have hpair (z z' : Phase) : pairScore f (fun x => K x+L x) s z z' =
      pairScore f K s z z'+pairScore f L s z z' := by simp [pairScore,inner_add_right]
  have hcenter (z z' : Phase) : centredScore f (fun x => K x+L x) s z z' =
      centredScore f K s z z'+centredScore f L s z z' := by
    unfold centredScore centreKernel
    rw [hH.2.2.1,hF.2.2.1,hG.2.2.1,hpair]
    have h1 := (hF.2.1 z).1
    have h2 := (hG.2.1 z).1
    have h3 : Integrable (fun a => pairScore f K s a z') (markLaw f s) :=
      (hF.2.1 z').1.congr (Eventually.of_forall fun a => tp_pairScore_symm (T:=T) (pad:=pad) (C:=C) (c:=c) hKo s z' a)
    have h4 : Integrable (fun a => pairScore f L s a z') (markLaw f s) :=
      (hG.2.1 z').1.congr (Eventually.of_forall fun a => tp_pairScore_symm (T:=T) (pad:=pad) (C:=C) (c:=c) hLo s z' a)
    simp_rw [hpair]
    rw [integral_add h1 h2,integral_add h3 h4]
    ring
  simp only [scoreSum,pairSum,hcenter,Finset.sum_add_distrib,mul_add]

end RepulsiveChaos
