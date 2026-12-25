module

public import ChaosF.Section7.Proofs.HatTestsBallEvent
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section7.Proofs.HatTestsVisitBallDet
public import ChaosF.Section7.Proofs.HatTestsVisitGeometry
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section5.Proofs.LightPositionTail
public import ChaosF.Section4.Proofs.TestedAnd

/-! # The translated Visits.ball clause of the hatted array tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S5 S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_visit_ball (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let y := fun i j t => ypos F L false Z i j t +
          if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧ ∀ S ⊆ Oᶜ,
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ x : Pos,
            ((S.filter fun i => ‖(Z i).1-x‖ ≤ logScale N^3*L.I.h ∧
              ∃ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j).card : ℝ) ≤
                (C*logScale N^m)*(1+N*L.I.h^3*(N*scTau N*z^2)) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ _ _ h => False.elim (hCf h.env.data.C_pos)⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ _ _ h => False.elim (hcf h.env.data.c_pos)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ _ _ h => False.elim (hp h.env.data.pad_pos)⟩
  let b := 2*a+2
  have hb : 0 < b := by unfold b; positivity
  have hκ' : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨B,hB,m,N₁,hcoarse⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl b hb
  obtain ⟨D,hD,N₂,hball⟩ := hat_tests_ball_event P hP Bs T pad Cf cf κ b B m hκ' hb χ hχ
  obtain ⟨E,hE,N₃,hlight⟩ := light_position_event T pad Cf cf b hCf hcf hb
  obtain ⟨_,_,_,_,N₄,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₅,hscale⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₆,habsolute⟩ := signed_incr_absolute_scales
  obtain ⟨N₇,houter⟩ := hat_tests_outer_budgets Cf κ 1 B hCf.le hκ' Bs m
  let C := B+D+E+4*D*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,m+20,N₁+N₂+N₃+N₄+N₅+N₆+N₇,?_⟩
  intro F N L hn h hOut
  let l := logScale N
  let p := likelihoodScale N
  let Λ := B*l^m
  let W := C*l^(m+20)
  let s := L.I.a
  let R₀ := (250000/gz 2 N)*Λ
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := by linarith
  have hp₁ : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)) (by norm_num [eta])
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  obtain ⟨G,hG,hG'⟩ := hcoarse F N s (by omega) h
  obtain ⟨H,hH,hH'⟩ := hball F N L (by omega) h hOut
  have hfData : ChaosData T pad Cf cf F.E.f := by rw [← h.time]; exact h.env.data
  have hsT : s ∈ Icc 0 T := by rw [← h.time]; exact ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  obtain ⟨J,hJ,hJ'⟩ := hlight F.E.f hfData N (by omega) h.two s hsT
  obtain ⟨hhat,hprob,hdenpos,_,_,_,hunit⟩ := hden F N s (by omega) h
  obtain ⟨_,_,_,hexp,_,hd,hs,_,hRbf,_,_,_,_,_,hf,hy,hu,_,_⟩ :=
    hscale N (by omega) F.E.β h.env.beta
  have hΓ := (habsolute N (by omega) h.two).2.1
  obtain ⟨hR₀,_,hrho,_,hshift,hshiftR,hshiftV,_⟩ := houter N (by omega) h.two L hOut.2.1
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hN0 _
  have hBf : 0 ≤ scBf N := Real.rpow_nonneg hN0.le _
  let Ω := Config N × (Fin N → Pos)
  let Y : Ω → Config N := fun q => shift q.1 q.2
  have hY : Measurable Y := by
    change Measurable (fun q : Config N × (Fin N → Pos) => shift q.1 q.2)
    unfold shift
    fun_prop
  let U := {q : Ω | ∀ i, ‖q.2 i‖ ≤ 1}
  have hU : MeasurableSet U := by
    have he : U = ⋂ i : Fin N, {q : Ω | ‖(Prod.snd q) i‖ ≤ 1} := by
      ext q
      simp only [U,mem_ofPred_eq,mem_iInter]
    rw [he]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : Ω → (Fin N → Pos)))).norm measurable_const)
  let X : Set Ω := Prod.fst ⁻¹' Gᶜ
  let X' : Set Ω := Y ⁻¹' Jᶜ
  let Bad := (X ∪ Hᶜ) ∪ X' ∪ Uᶜ
  have hBad : MeasurableSet Bad := (((measurable_fst hG.1.compl).union hH.1.compl).union
    (hY hJ.1.compl)).union hU.compl
  have hmaps := cur_joint_array_maps s P hP Bs T pad Cf cf h hhat hprob hdenpos
  have hXmass : curJointLaw F N s X = (Measure.pi fun _ : Fin N => F.hatLaw N s) Gᶜ := by
    change curJointLaw F N s (Prod.fst ⁻¹' Gᶜ) = _
    rw [← Measure.map_apply measurable_fst hG.1.compl,hmaps.1]
  have hX'mass : curJointLaw F N s X' = productLaw F.E.f s N Jᶜ := by
    change curJointLaw F N s (Y ⁻¹' Jᶜ) = _
    rw [← Measure.map_apply hY hJ.1.compl,hmaps.2]
  have hUmass : curJointLaw F N s Uᶜ = 0 := cur_joint_unit s P hP Bs T pad Cf cf h hhat hprob hunit
  have hmass : curJointLaw F N s Bad ≤ ENNReal.ofReal (Real.exp (-2*a*p)) := by
    unfold Bad
    refine (measure_union_le _ _).trans ?_
    rw [hUmass,add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [hX'mass]
    have hGH : curJointLaw F N s (X ∪ Hᶜ) ≤ ENNReal.ofReal (Real.exp (-(2*a+1)*p)) := by
      refine (measure_union_le _ _).trans ?_
      rw [hXmass]
      exact (add_le_add (by simpa only [one_mul] using hG.2) hH.2).trans
        (confidence_two (a := 2*a+1) (a' := b) (by unfold b; linarith) hp₁)
    have hJmass : productLaw F.E.f s N Jᶜ ≤ ENNReal.ofReal (Real.exp (-(2*a+1)*p)) := by
      refine (by simpa only [one_mul] using hJ.2 : _ ≤ ENNReal.ofReal (Real.exp (-b*p))).trans ?_
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by unfold b; linarith [mul_nonneg (show 0≤p by linarith) zero_le_one]))
    simpa only [neg_mul] using (add_le_add hGH hJmass).trans (confidence_two (a := 2*a) le_rfl hp₁)
  refine cur_offgood_of_joint s a P hP Bs T pad Cf cf h hhat hprob Bad hBad _ ?_ hmass
  intro Zh ξ hGood
  have hZh : Zh ∈ G := by by_contra hn; exact hGood (Or.inl (Or.inl (Or.inl hn)))
  have hHq : (Zh,ξ) ∈ H := by by_contra hn; exact hGood (Or.inl (Or.inl (Or.inr hn)))
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := by
    have HH : (Zh,ξ) ∈ U := by by_contra hn; exact hGood (Or.inr hn)
    exact HH
  let Z := shift Zh ξ
  have hZJ : Z ∈ J := by by_contra hn; exact hGood (Or.inl (Or.inr hn))
  let y i j t := ypos F L false Z i j t +
    if F.mult s Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  obtain ⟨S₁,hS₁⟩ := hG' Zh hZh
  obtain ⟨O,hO,hballs⟩ := hH' (Zh,ξ) hHq
  let O₁ := Finset.univ.filter fun i => l^2 < ‖(Z i).1‖
  have hO₁ : (O₁.card : ℝ) ≤ E*p := hJ' Z hZJ
  refine ⟨(S₁ᶜ ∪ O) ∪ O₁, ?_, ?_⟩
  · have h₁ : ((S₁ᶜ ∪ O).card : ℝ) ≤ (S₁ᶜ.card : ℝ)+O.card := by exact_mod_cast Finset.card_union_le S₁ᶜ O
    have h₂ : (((S₁ᶜ ∪ O) ∪ O₁).card : ℝ) ≤ ((S₁ᶜ ∪ O).card : ℝ)+O₁.card := by
      exact_mod_cast Finset.card_union_le (S₁ᶜ ∪ O) O₁
    refine (h₂.trans (add_le_add (h₁.trans (add_le_add hS₁.missing hO)) hO₁)).trans ?_
    have h₃ : l^m ≤ l^(m+20) := pow_le_pow_right₀ hl (by omega)
    have h₄ : l^20 ≤ l^(m+20) := pow_le_pow_right₀ hl (by omega)
    have h₅ : 1 ≤ l^(m+20) := one_le_pow₀ hl
    calc
      _ ≤ (B*l^(m+20))*p + (D*l^(m+20))*p + (E*l^(m+20))*p := by
        gcongr
        exact le_mul_of_one_le_right hE.le h₅
      _ ≤ W*p := by dsimp [W,C]; nlinarith [show 0 ≤ 4*D*B*l^(m+20)*p by positivity]
  · intro S hS z hz x
    let A₀ := D*l^20*(1+N*L.I.h^3*(N*scTau N*z^2))
    have hh : 0 ≤ L.I.h := by rw [hOut.2.1.1]; exact Real.rpow_nonneg hN0.le _
    have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
    have hSsub : S ⊆ S₁ := by
      intro i hi
      by_contra hn
      exact Finset.mem_compl.mp (hS hi) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_compl.mpr hn)))
    have hrow (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
        hatRowOK F L R₀ Zh i j :=
      hat_tests_survivor_row L χ P hP Bs T pad Cf cf Λ h hOut.1 Zh S₁ hS₁ hexp hR hτ hf hy hu i (hSsub hi) j (hSsub hj)
    have hadj (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S)
        (hf' : Fine F L false Z y κ z (Icc L.I.b L.T') i j) :
        (F.cgraph s Zh 20).Adj i j := by
      have hzR : 2*(κ*z) ≤ scRf N/2 := by nlinarith [hz.2]
      exact hat_tests_fine_coarse_adj L χ P hP Bs T pad Cf cf h hOut.1 hOut.2.1 Zh ξ hξ hexp hR hτ hΓ
        hshift hshiftR hshiftV (hs.trans (by linarith)) hRbf R₀ κ z hR₀ hκ'.le
        (hε.le.trans hz.1) hzR i j (hrow i hi j hj) hf'
    refine (hat_tests_visit_ball_det F L false Zh Z y S₁ S κ Λ z A₀ x hSsub hS₁ hΛ hA₀ hadj ?_).trans ?_
    · intro k M hM he
      refine hballs z hz x k M hM (fun e => ?_)
      obtain ⟨hi,hj,hf,hpos⟩ := he e
      have havoid (i : Fin 2) : M e i ∉ O := by
        have hi' : M e i ∈ S := by fin_cases i <;> assumption
        exact fun hm => Finset.mem_compl.mp (hS hi') (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hpos' : ‖(Z (M e 0)).1‖ ≤ l^2 := by
        by_contra! hn
        exact Finset.mem_compl.mp (hS hi) (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      exact ⟨havoid,hpos',hrow _ hi _ hj,
        hat_tests_survivor_speed L P Bs T pad Cf cf Λ h Zh ξ S₁ hS₁ hd _ (hSsub hi) _ (hSsub hj),hf,hpos⟩
    · have hCW : 4*D*B ≤ C := by unfold C; linarith
      calc
        _ = (4*D*B)*l^(m+20)*(1+N*L.I.h^3*(N*scTau N*z^2)) := by unfold A₀ Λ; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW (by positivity)) (by positivity)

end ChaosF.Proofs
