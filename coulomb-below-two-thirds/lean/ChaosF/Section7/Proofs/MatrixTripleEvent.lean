module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixRadiusGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def matrixTripleWeight (U : ℝ) (B : Phase→Phase→ℝ) (w : Fin 3→Phase) : ℝ :=
  if ‖(w 0).2‖≤U ∧ ‖(w 1).2‖≤U then B (w 0) (w 2) else 0

theorem matrix_triple_weight_facts (U : ℝ) (B : Phase→Phase→ℝ)
    (hB : Measurable (Function.uncurry B)) (hB₀ : ∀ z w,0≤B z w) :
    Measurable (matrixTripleWeight U B) ∧ (∀ w,0≤matrixTripleWeight U B w) ∧
      ∀ w (x : Pos),matrixTripleWeight U B (Function.update w 1 (x,(w 1).2))=matrixTripleWeight U B w := by
  have hp : Measurable (fun w : Fin 3→Phase=>(w 0,w 2)) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hBm : Measurable (fun w : Fin 3→Phase=>B (w 0) (w 2)) := hB.comp hp
  refine ⟨?_,?_,?_⟩
  · unfold matrixTripleWeight
    exact Measurable.ite ((measurableSet_le (measurable_pi_apply (0:Fin 3)).snd.norm measurable_const).inter
      (measurableSet_le (measurable_pi_apply (1:Fin 3)).snd.norm measurable_const)) hBm measurable_const
  · intro w
    unfold matrixTripleWeight
    split_ifs <;> first | exact hB₀ _ _ | exact (show (0:ℝ)≤0 from le_rfl)
  · intro w x
    unfold matrixTripleWeight
    simp [Function.update_of_ne]

noncomputable def matrixTripleAux {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) :=
  matrixTripleWeight (logScale N^2) (matrixTheta F N (L.I.from' back))

noncomputable def matrixTripleActual {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z : ℝ) :=
  matrixProbeTuple F L back κ z (fun w : Fin 3→Phase=>charge N/z^2*matrixTripleAux F L back w)

set_option maxHeartbeats 500000 in
theorem matrix_triple_coarse_mean {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) :
    let s := L.I.from' back
    let μ := RepulsiveChaos.markLaw F.E.f s
    (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 3→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (matrixTripleAux F L back w)) w ∂(Measure.pi fun _ : Fin 3=>μ))≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) := by
  intro s μ
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have H := matrix_tree_three_mean μ (fun z w=>ENNReal.ofReal (A z w))
    (fun z w=>ENNReal.ofReal (B z w)) hAm.ennreal_ofReal hBm.ennreal_ofReal _ _ hAmean hBmean
  refine (lintegral_mono (g:=fun w : Fin 3→Phase=>ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))) ?_).trans H
  intro w
  let G := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 3→Phase=>True)
  change G.indicator (fun w=>ENNReal.ofReal (matrixTripleAux F L back w)) w≤_
  by_cases hg : w∈G
  swap
  · rw [indicator_of_notMem hg]; exact bot_le
  rw [indicator_of_mem hg]
  by_cases hspeed : ‖(w 0).2‖≤logScale N^2 ∧ ‖(w 1).2‖≤logScale N^2
  swap
  · simp [matrixTripleAux,matrixTripleWeight,hspeed]
  have hA : A (w 0) (w 1)=1 := matrix_coarse_weight_dom s P Bs T pad Cf cf hF hpad L.I.b L.T' w hg hspeed.1 hspeed.2
  change ENNReal.ofReal (matrixTripleAux F L back w)≤ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))
  rw [hA,ENNReal.ofReal_one,one_mul]
  change ENNReal.ofReal (matrixTripleWeight (logScale N^2) B w)≤_
  unfold matrixTripleWeight
  rw [ite_eq_left hspeed]

theorem matrix_scale_indicator_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (E : Set X) (hE : MeasurableSet E) (W : X→ℝ) (hW : Measurable W)
    (c M : ℝ) (hc : 0≤c)
    (hM : (∫⁻ w,E.indicator (fun w=>ENNReal.ofReal (W w)) w ∂μ)≤ENNReal.ofReal M) :
    (∫⁻ w,E.indicator (fun w=>ENNReal.ofReal (c*W w)) w ∂μ)≤ENNReal.ofReal (c*M) := by
  have hEq (w : X) : E.indicator (fun w=>ENNReal.ofReal (c*W w)) w=
      ENNReal.ofReal c*E.indicator (fun w=>ENNReal.ofReal (W w)) w := by
    by_cases hw : w∈E <;> simp [hw,ENNReal.ofReal_mul hc]
  simp_rw [hEq]
  rw [lintegral_const_mul _ (hW.ennreal_ofReal.indicator hE),ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hM _

set_option maxHeartbeats 800000 in
/-- The constant-displacement part uses the actual weighted fine pair
and full-window encounter triple, with total mean O_L(N τ³). -/
theorem matrix_triple_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := matrixTripleActual F L back κ z
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤3*(2*Real.exp 1+6)*k ∧
          ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),U a Z≤
            (2*Real.exp 1+6)*(C*logScale N^3*(N*scTau N^3)) := by
  obtain ⟨Cp,hCp,N₀,hprobe⟩ := matrix_probe_weighted_test_pos P Bs T pad Cf cf κ hκ 1
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let K := 1+Cp * |A| * |B|
  refine ⟨K,by unfold K; positivity,N₀,?_⟩
  intro F N L back Λ hN hF hL hpad z hz k hk μ U
  let s := L.I.from' back
  let μ₀ := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ₀) rfl
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hlog : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hF.two)
  let Q := fun w : Fin 3→Phase=>charge N/z^2*matrixTripleAux F L back w
  obtain ⟨haux,haux₀,hauxf⟩ := matrix_triple_weight_facts (logScale N^2) (matrixTheta F N s) hBm hB₀
  have hQ : Measurable Q := measurable_const.mul haux
  have hQ₀ (w : Fin 3→Phase) : 0≤Q w := mul_nonneg (div_nonneg hq (sq_nonneg _)) (haux₀ w)
  have hQf (w : Fin 3→Phase) (x : Pos) : Q (Function.update w 1 (x,(w 1).2))=Q w :=
    congrArg (fun t=>charge N/z^2*t) (hauxf w x)
  let m₀ := (charge N/z^2)*(|A| * scTau N*scRf N^2*logScale N^2)*(|B| * charge N*scTau N^2*logScale N)
  have hm₀ : 0≤m₀ := by unfold m₀; positivity
  have hmean : (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 3→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (Q w)) w ∂(Measure.pi fun _ : Fin 3=>μ₀))≤ENNReal.ofReal m₀ := by
    have hM := matrix_triple_coarse_mean F L back P Bs T pad Cf cf hF hpad
    have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
    have hB : 0≤B := by unfold B; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
    rw [←ENNReal.ofReal_mul (show 0≤A*scTau N*scRf N^2*logScale N^2 by positivity)] at hM
    have hM' := matrix_scale_indicator_mean (Measure.pi fun _ : Fin 3=>μ₀)
      (arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 3→Phase=>True))
      (arr_probe_coarse_meas s P Bs T pad Cf cf hF hpad L.I.b L.T' _ (by simp))
      (matrixTripleAux F L back) haux (charge N/z^2) _ (div_nonneg hq (sq_nonneg _)) hM
    simpa only [Q,m₀,abs_of_nonneg hA,abs_of_nonneg hB,mul_assoc] using hM'
  obtain ⟨G,hGm,hGp,hG⟩ := hprobe F N L back hN hF hL.order hL.stop Q hQ hQ₀ hQf m₀ hm₀ hmean z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ
  let D := K*logScale N^3*(N*scTau N^3)
  have hD : 0<D := by unfold D; positivity [show 0<logScale N from zero_lt_one.trans_le (prc_logScale_ge_one hF.two)]
  have hscale : (N:ℝ)^3*(Cp*(z/scRf N)^2*m₀)≤D := by
    have he : (N:ℝ)^3*(Cp*(z/scRf N)^2*m₀)=Cp * |A| * |B| * logScale N^3*(N*scTau N^3) := by
      unfold m₀ charge
      field_simp [hn.ne',hz₀.ne',hR.ne']
    rw [he]
    have hK : Cp * |A| * |B|≤K := by unfold K; linarith
    unfold D
    gcongr
  let S := fun a : Fin 3→Fin N=>Finset.univ.image a
  have hcard (a : Fin 3→Fin N) : (S a).card≤3 := Finset.card_image_le.trans_eq (by simp)
  have hU (a : Fin 3→Fin N) : 0≤U a Z := by
    unfold U matrixTripleActual matrixProbeTuple
    split_ifs <;> first | exact hQ₀ _ | exact (show (0:ℝ)≤0 from le_rfl)
  obtain ⟨O,hO,hMass⟩ := matrix_fractional_confidence_trim S 3 hcard (fun a=>U a Z) hU D k hD
    (by exact_mod_cast (show 0<k by omega))
    (fun w hw J hJ hj=>by
      apply (hG Z hZ w hw J hJ hj).trans
      have H := mul_le_mul_of_nonneg_left hscale (show 0≤2*Real.exp 1 by positivity)
      norm_num at H ⊢
      linarith)
  refine ⟨O,by norm_num at hO ⊢; exact hO,?_⟩
  have he : (Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O))=Finset.univ.filter (fun a=>Disjoint O (S a)) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hj
      exact h r hi
    · intro h r hr
      exact Finset.disjoint_left.mp h hr (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rw [he]
  norm_num at hMass ⊢
  exact hMass

end ChaosF.Proofs
