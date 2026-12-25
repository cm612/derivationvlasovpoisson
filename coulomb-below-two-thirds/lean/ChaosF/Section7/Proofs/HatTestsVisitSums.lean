module

public import ChaosF.Section7.Proofs.HatTestsVisitTail
public import ChaosF.Section7.Proofs.HatTestsVisitGeometry
public import ChaosF.Section7.Proofs.HatTestsVisitMass
public import ChaosF.Section7.Proofs.HatTestsVisitTrim
public import ChaosF.Section7.Proofs.HatTestsCoarse

/-! # The translated visit mass and square clauses of the hatted tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_visit_sums (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let y := fun i j t => ypos F L false Z i j t +
          if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ S ⊆ Oᶜ,
            (∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
              Uw F L false Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L false Z i j) ≤
                (C*logScale N^m)*(N*scTau N*z)) ∧
            (∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
              (Uw F L false Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L false Z i j))^2 ≤
                (C*logScale N^m)*scTau N) := by
  by_cases hCf : 0 ≤ Cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ _ _ h => False.elim (hCf h.env.data.C_pos.le)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ _ _ h => False.elim (hp h.env.data.pad_pos)⟩
  let b := 2*a+1
  have hb : 0 < b := by unfold b; positivity
  have hκ' : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨B,hB,m,N₁,hcoarse⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl b hb
  obtain ⟨C,hC,N₂,htail⟩ := hat_tests_visit_tail_family P hP Bs T pad Cf cf κ b B m hκ' hb χ hχ
  obtain ⟨D,hD,N₃,hgrid⟩ := arr_visit_grid
  obtain ⟨_,_,_,_,N₄,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  obtain ⟨N₅,hscale⟩ := cur_shift_launch_scales Cf pad hp Bs
  obtain ⟨N₆,habsolute⟩ := signed_incr_absolute_scales
  let Cj := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  obtain ⟨N₇,houter⟩ := hat_tests_outer_budgets Cf κ 1 B hCf hκ' Bs m
  let E := B + D*(4*C+2) + D*1024*(4*C+2)*(2*B)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,hE,m+10,N₁+N₂+N₃+N₄+N₅+N₆+N₇,?_⟩
  intro F N L hn h hOut
  let l := logScale N
  let p := likelihoodScale N
  let Λ := B*l^m
  let W := E*l^(m+10)
  let s := L.I.a
  let R₀ := (250000/gz 2 N)*Λ
  have hl : 1 ≤ l := st_logScale_one h.two
  have hp₁ : 1 ≤ p := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)) (by norm_num [eta])
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity [show 0 ≤ l by linarith]
  have hW : Λ ≤ W := by
    dsimp [Λ,W]
    gcongr <;> try omega
    dsimp [E]
    linarith [show 0 ≤ D*(4*C+2) by positivity,
      show 0 ≤ D*1024*(4*C+2)*(2*B) by positivity]
  obtain ⟨K,hK,hK',hparams,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  obtain ⟨G,hG,hG'⟩ := hcoarse F N s (by omega) h
  obtain ⟨H,hH,hH'⟩ := htail F N L (by omega) h hOut K hK'
    (fun x hx => ⟨(hparams x hx).1,(hparams x hx).2.1⟩)
  obtain ⟨hhat,hprob,hdenpos,_,_,_,hunit⟩ := hden F N s (by omega) h
  obtain ⟨_,_,_,hexp,_,hd,hs,_,hRbf,_,_,_,_,_,hf,hy,hu,_,_⟩ :=
    hscale N (by omega) F.E.β h.env.beta
  have hΓ := (habsolute N (by omega) h.two).2.1
  obtain ⟨hR₀,_,hrho,_,hshift,hshiftR,hshiftV,_⟩ := houter N (by omega) h.two L hOut.2.1
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hN0 _
  let Ω := Config N × (Fin N → Pos)
  let U := {q : Ω | ∀ i, ‖q.2 i‖ ≤ 1}
  have hU : MeasurableSet U := by
    have he : U = ⋂ i : Fin N, {q : Ω | ‖q.2 i‖ ≤ 1} := by ext; simp [U]
    rw [he]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_snd).norm measurable_const)
  let X : Set Ω := Prod.fst ⁻¹' Gᶜ
  let Bad := (X ∪ Hᶜ) ∪ Uᶜ
  have hX : MeasurableSet X := measurable_fst hG.1.compl
  have hBad : MeasurableSet Bad := (hX.union hH.1.compl).union hU.compl
  have hXmass : curJointLaw F N s X = (Measure.pi fun _ : Fin N => F.hatLaw N s) Gᶜ := by
    change curJointLaw F N s (Prod.fst ⁻¹' Gᶜ) = _
    rw [← Measure.map_apply measurable_fst hG.1.compl,
      (cur_joint_array_maps s P hP Bs T pad Cf cf h hhat hprob hdenpos).1]
  have hUmass : curJointLaw F N s Uᶜ = 0 := cur_joint_unit s P hP Bs T pad Cf cf h hhat hprob hunit
  have hmass : curJointLaw F N s Bad ≤ ENNReal.ofReal (Real.exp (-2*a*p)) := by
    unfold Bad
    refine (measure_union_le _ _).trans ?_
    rw [hUmass,add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [hXmass]
    refine (add_le_add hG.2 hH.2).trans ?_
    simpa only [one_mul,neg_mul] using (confidence_two (a := 2*a) (a' := b) le_rfl hp₁)
  refine cur_offgood_of_joint s a P hP Bs T pad Cf cf h hhat hprob Bad hBad _ ?_ hmass
  intro Zh ξ hGood
  have hZh : Zh ∈ G := by
    by_contra hn
    exact hGood (Or.inl (Or.inl hn))
  have hHq : (Zh,ξ) ∈ H := by
    by_contra hn
    exact hGood (Or.inl (Or.inr hn))
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := by
    have H : (Zh,ξ) ∈ U := by by_contra hn; exact hGood (Or.inr hn)
    exact H
  obtain ⟨S₁,hS₁⟩ := hG' Zh hZh
  let Z := shift Zh ξ
  let y := fun i j t => ypos F L false Z i j t +
    if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  let ok := fun i j => hatRowOK F L R₀ Zh i j
  have hrow (i : Fin N) (hi : i ∈ S₁) (j : Fin N) (hj : j ∈ S₁) : ok i j :=
    hat_tests_survivor_row L χ P hP Bs T pad Cf cf Λ h hOut.1 Zh S₁ hS₁ hexp hR hτ hf hy hu i hi j hj
  obtain ⟨O,hO,hbins⟩ := hat_tests_visit_bins F L false Z y ok κ C hC h.two K
    (fun x hx hb => hH' (Zh,ξ) hHq x hx (by
      obtain ⟨M,hM,he⟩ := hb
      exact ⟨M,hM,fun e => ⟨(he e).1,(he e).2.2,(he e).2.1⟩⟩))
  refine ⟨S₁ᶜ ∪ O, ?_, ?_⟩
  · have hcard : ((S₁ᶜ ∪ O).card : ℝ) ≤ (S₁ᶜ.card : ℝ) + O.card := by
      exact_mod_cast Finset.card_union_le S₁ᶜ O
    calc
      _ ≤ Λ*p + K.card*(4*C+2)*p := hcard.trans (add_le_add hS₁.missing hO)
      _ ≤ W*p := by
        have hK₂ : (K.card : ℝ) ≤ D*l^2 := hK
        have hK' : K.card*(4*C+2) ≤ D*(4*C+2)*l^(m+10) := by
          calc
            _ ≤ (D*l^2)*(4*C+2) := mul_le_mul_of_nonneg_right hK₂ (by positivity)
            _ = D*(4*C+2)*l^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (by positivity)
        have hB' : Λ ≤ B*l^(m+10) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hB.le
        have hsum : Λ + K.card*(4*C+2) ≤ W := by
          refine (add_le_add hB' hK').trans ?_
          unfold W E
          rw [add_mul,add_mul]
          exact le_add_of_nonneg_right (by positivity)
        exact (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hsum (by linarith) :
          Λ*p + K.card*(4*C+2)*p ≤ W*p)
  · intro S hS
    have hSsub : S ⊆ S₁ := by
      intro i hi
      by_contra hn
      exact Finset.mem_compl.mp (hS hi) (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))
    have hSO : S ⊆ Oᶜ := fun i hi => Finset.mem_compl.mpr
      (fun hm => Finset.mem_compl.mp (hS hi) (Finset.mem_union_right _ hm))
    have hBf : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hadj (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S)
        (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
        (hf' : Fine F L false Z y κ z (Icc L.I.b L.T') i j) :
        (F.cgraph L.I.a Zh 20).Adj i j := by
      have hzR : 2*(κ*z) ≤ scRf N/2 := by nlinarith [hz.2]
      exact hat_tests_fine_coarse_adj L χ P hP Bs T pad Cf cf h hOut.1 hOut.2.1 Zh ξ hξ hexp hR hτ hΓ
        hshift hshiftR hshiftV (hs.trans (by linarith)) hRbf R₀ κ z hR₀ hκ'.le
        (hε.le.trans hz.1) hzR i j (hrow i (hSsub hi) j (hSsub hj)) hf'
    refine hat_tests_visit_sums_of_bins h.two F L false Zh Z y S₁ S κ Λ W C hΛ hC hε hSsub hS₁
      hadj (fun i hi j hj => hat_tests_survivor_speed L P Bs T pad Cf cf Λ h Zh ξ S₁ hS₁ hd
        i (hSsub hi) j (hSsub hj)) K hparams hcover ?_ hW ?_
    · intro x hx B' D' hD'
      have he : ((S ×ˢ S).filter fun e => ok e.1 e.2 ∧
          Fine F L false Z y κ x.1 (Icc L.I.b L.T') e.1 e.2 ∧ spd F L false Z e.1 e.2 ≤ 2*x.2) = B' := by
        ext e
        simp only [B',Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1,h.2.2⟩
        · intro he
          obtain ⟨hi,hj⟩ := Finset.mem_product.mp he.1
          exact ⟨he.1,hrow e.1 (hSsub hi) e.2 (hSsub hj),he.2⟩
      have hD'' : ∀ i, (((S ×ˢ S).filter fun e => ok e.1 e.2 ∧
          Fine F L false Z y κ x.1 (Icc L.I.b L.T') e.1 e.2 ∧ spd F L false Z e.1 e.2 ≤ 2*x.2).filter
          fun e => e.1 = i ∨ e.2 = i).card ≤ D' := by rw [he]; exact hD'
      simpa only [he] using hbins S hSO x hx D' hD'' 
    · calc
        _ ≤ (D*l^2)*(1024*l^8*((4*C+2)*(2*Λ))) := by gcongr
        _ = (D*1024*(4*C+2)*(2*B))*l^(m+10) := by dsimp [Λ]; rw [pow_add]; ring
        _ ≤ W := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end ChaosF.Proofs
