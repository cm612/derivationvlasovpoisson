module
public import RieszChaos.ProofsB.Cut.OuterMixNear
public import RieszChaos.ProofsB.Cut.DefectMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

theorem cut_outer_add_bound {N : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ}
    {P Q : Config N → ℝ} {A B : ℝ}
    (hP : Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ A)
    (hQ : Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ B) :
    Integrable (fun Z => P Z + Q Z) (productLaw f s N) ∧
      configL1Norm f s (fun Z => P Z + Q Z) ≤ A+B := by
  refine ⟨hP.1.add hQ.1,?_⟩
  unfold configL1Norm
  refine (integral_mono (hP.1.add hQ.1).abs (hP.1.abs.add hQ.1.abs)
    (fun Z => abs_add_le _ _)).trans ?_
  change (∫ Z, |P Z| + |Q Z| ∂productLaw f s N) ≤ _
  rw [integral_add hP.1.abs hQ.1.abs]
  exact add_le_add hP.2 hQ.2


set_option maxHeartbeats 670000 in
theorem cut_outer_mix_force_sum {N : ℕ} {α b s d A W B C E X : ℝ} {f g : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (hn : 1 ≤ N)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (hG : Measurable (Function.uncurry G))
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hb : 0 < b) (hb1 : b ≤ 1) (hd : d ≤ 2-α)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal A)
    (hw : ∀ i x, (∫⁻ j, ENNReal.ofReal (‖G i j‖ * ‖rieszKernel α (position j - x)‖)
      ∂vlasovMeasure f s) ≤ ENNReal.ofReal W)
    (hK : ∀ x : Pos, (∫⁻ z : Phase, ENNReal.ofReal ‖ind_Kin α b (x-position z)‖
      ∂vlasovMeasure f s) ≤ ENNReal.ofReal (B*b^(3-α)))
    (hi : ∀ x : Pos, Integrable (fun w : Phase => rieszKernel α (x-position w)) (vlasovMeasure f s))
    (he : Measurable (rieszField α g s))
    (hF : ∀ x : Pos, let M := ∫ y : Phase, rieszKernel α (x-position y) ∂vlasovMeasure f s
      ‖M‖ ≤ C ∧ ‖M-rieszField α g s x‖ ≤ E*(N:ℝ)^(-2:ℝ))
    (ho : let V := midForceTriple (N:=N) G (ind_kout α f b s)
      Integrable V (productLaw f s N) ∧ configL1Norm f s V ≤ X) :
    let Y := cut_outer_force_sum (N:=N) α G (rieszField α g s)
    Integrable Y (productLaw f s N) ∧
    configL1Norm f s Y ≤ W + 2*C*A + 2*(N:ℝ)*A*(B*b^(1+d)) + E*A/(N:ℝ) + X := by
  intro Y
  let M (x : Pos) := ∫ y : Phase, rieszKernel α (x-position y) ∂vlasovMeasure f s
  let U (i j : Phase) := rieszKernel α (position i-position j) - 2 • M (position i)
  let P := midOrderedPair (N:=N) G U
  let V := midForceTriple (N:=N) G (ind_kin α f b s)
  let R := midForceTriple (N:=N) G (ind_kout α f b s)
  let Z := cut_outer_defect_sum (N:=N) G M (rieszField α g s)
  have hm : Measurable M := inddb_conv_meas (indd_kernel_meas α)
  have hP := cut_nine_pair (f:=f) (s:=s) hn α G (fun i => M (position i))
    hC hG (hm.comp measurable_fst) (fun i => (hF _).1) hrow hw hW hA
  have hV := cut_outer_mix_near hn G hG hA hB hb hb1 hd hrow hK
  have hZ := cut_defect_pair_field (f:=f) (s:=s) hn G
    (fun i _ => M (position i) - rieszField α g s (position i)) hA hE hG
    ((hm.sub he).comp (measurable_fst.comp measurable_fst :
      Measurable (fun p : Phase × Phase => position p.1))) hrow (fun i _ => (hF _).2)
  have heq : Y = fun z => P z + V z + Z z + R z := by
    funext z
    have ht := cut_outer_mix_balance α G M (rieszField α g s) (ind_kout α f b s) z
    have hk : (fun i k : Phase => rieszKernel α (position i-position k) - M (position i) -
      ind_kout α f b s i k) = ind_kin α f b s := funext fun i => funext fun k => cut_outer_mix_kin_eq hi i k
    dsimp only at ht
    rw [hk] at ht
    exact sub_eq_iff_eq_add.mp ht
  rw [heq]
  exact cut_outer_add_bound (cut_outer_add_bound (cut_outer_add_bound hP hV) hZ) ho

end RieszChaos.ProofsB
