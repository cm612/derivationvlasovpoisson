module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixRawTests
public import ChaosF.Section7.Proofs.MatrixRawSelect

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

structure HatMatrixProbeBounds {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (y : Fin N→Fin N→ℝ→Pos) (κ z A : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  triple : matrixTripleSum S (fun i j=>Ww F L back Z y κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun _ _ _=>1)≤A*(N*scTau N^3)
  four : matrixTripleSum S (fun i j=>Ww F L back Z y κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ j l)≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)
  five : ∀ third : Bool,matrixTripleSum S (fun i j=>Ww F L back Z y κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
        L.I.Bker F.E back L.I.d (Z (if third then k else i)) (Z l)*bn F L back Z S₀ l n)≤
      A*(N*scTau N^3*L.I.h*dPlus L.I.h N+
        likelihoodScale N*(charge N/(F.E.ε N)^2)*Real.sqrt (L.I.h/likelihoodScale N))

set_option maxHeartbeats 800000 in
theorem hat_matrix_raw_select {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (p : Config N×(Fin N→Pos))
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ κ z A Λ₀ B₀ : ℝ) (k : ℕ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (hz : z∈Icc (F.E.ε N) (scRho N)) (hA : 0≤A) (hΛ₀ : 0≤Λ₀)
    (S₀ : Finset (Fin N)) (hp : L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2))
    (hcap : ∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d ((shift p.1 p.2) i) ((shift p.1 p.2) l))≤Λ₀)
    (hu : ∀ i,‖p.2 i‖≤1)
    (hRaw : HatMatrixRawTests F L χ κ z A B₀ k p) :
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*matrixDelK*k ∧
      ∀ S⊆S₀\O,∀ Λ₁ : ℝ,0≤Λ₁→
        (∀ i∈S,(((S.erase i).filter (Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)→
        (∀ i∈S,∑ j∈S.erase i,Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i j≤Λ₁)→
        (∀ i∈S,∀ j∈S,Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
          hatMatrixMask F L B₀ i j p.1 ∧ hatMatrixMask F L B₀ j i p.1)→
        HatMatrixProbeBounds F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (matrixSelectK N k A Λ₀ Λ₁) S₀ S := by
  classical
  let Z := shift p.1 p.2
  let back := false
  obtain ⟨O3,hO3,hMass3⟩ := hRaw.triple
  obtain ⟨O4,hO4,hMass4⟩ := hRaw.four S₀ Λ₀ hp
  obtain ⟨Oh0,hOh0,hMassh0⟩ := hRaw.heavy false S₀ Λ₀ hp hcap
  obtain ⟨Oh1,hOh1,hMassh1⟩ := hRaw.heavy true S₀ Λ₀ hp hcap
  let O := O3∪O4∪Oh0∪Oh1
  have hcard : (O.card:ℝ)≤(O3.card:ℝ)+O4.card+Oh0.card+Oh1.card := by
    unfold O
    exact (show ((O3∪O4∪Oh0∪Oh1).card:ℝ)≤(O3∪O4∪Oh0).card+Oh1.card by exact_mod_cast Finset.card_union_le _ _).trans
      (add_le_add_left ((show ((O3∪O4∪Oh0).card:ℝ)≤(O3∪O4).card+Oh0.card by exact_mod_cast Finset.card_union_le _ _).trans
        (add_le_add_left (show ((O3∪O4).card:ℝ)≤O3.card+O4.card by exact_mod_cast Finset.card_union_le _ _) _)) _)
  let D := 1+(⌈Λ₀⌉₊:ℝ)
  have hD : 1≤D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) ⌈Λ₀⌉₊]
  have hD2 : D≤D^2 := by nlinarith [sq_nonneg (D-1)]
  have hD1 : 1≤D^2 := hD.trans hD2
  have E3 := mul_le_mul_of_nonneg_right hD1 (show 0≤3*(2*Real.exp 1+6)*(k:ℝ) by positivity)
  have E4 := mul_le_mul_of_nonneg_right hD2 (show 0≤4*(2*Real.exp 1+8)*(k:ℝ) by positivity)
  refine ⟨O,?_,?_⟩
  · unfold matrixDelK
    change (O.card:ℝ)≤D^2*_*_
    change (O4.card:ℝ)≤D*(4*(2*Real.exp 1+8)*k) at hO4
    change (Oh0.card:ℝ)≤D^2*(5*(2*Real.exp 1+10)*k) at hOh0
    change (Oh1.card:ℝ)≤D^2*(5*(2*Real.exp 1+10)*k) at hOh1
    nlinarith only [hcard,hO3,hO4,hOh0,hOh1,E3,E4]
  intro S hS Λ₁ hΛ₁ hFine hTr hmask
  have hS₀ : S⊆S₀ := fun i hi=>(Finset.mem_sdiff.mp (hS hi)).1
  have hS3 : ∀ i∈S,i∉O3 := fun i hi=>fun h=>(Finset.mem_sdiff.mp (hS hi)).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hS4 : S⊆S₀\O4 := fun i hi=>Finset.mem_sdiff.mpr ⟨hS₀ hi,fun h=>(Finset.mem_sdiff.mp (hS hi)).2
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩
  have hSh0 : S⊆S₀\Oh0 := fun i hi=>Finset.mem_sdiff.mpr ⟨hS₀ hi,fun h=>(Finset.mem_sdiff.mp (hS hi)).2
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
  have hSh1 : S⊆S₀\Oh1 := fun i hi=>Finset.mem_sdiff.mpr ⟨hS₀ hi,fun h=>(Finset.mem_sdiff.mp (hS hi)).2
    (Finset.mem_union_right _ h)⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hp₀ : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog := prc_logScale_ge_one hF.two
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData L.I.a
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hΘ,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨_,hB,_,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=μ) rfl
  have hnear := matrix_near_price_nonneg L.I F.E back hh hL.order
  have hU3 (a : Fin 3→Fin N) : 0≤hatMatrixTripleActual F L χ κ z B₀ a p := by
    unfold hatMatrixTripleActual hatMatrixProbeTuple hatMatrixActualWeight
    split_ifs
    · apply mul_nonneg (div_nonneg hq (sq_nonneg _))
      unfold matrixTripleAux matrixTripleWeight
      split_ifs <;> first | exact hΘ _ _ | exact le_rfl
    · exact le_rfl
  have hU4 (a : Fin 4→Fin N) : 0≤hatMatrixFourActual F L χ κ z B₀ a p := by
    unfold hatMatrixFourActual hatMatrixProbeTuple hatMatrixActualWeight
    split_ifs
    · apply mul_nonneg (div_nonneg hq (sq_nonneg _))
      unfold matrixFourAux matrixFourWeight
      split_ifs <;> first | exact mul_nonneg (hΘ _ _) (hnear _ _) | exact le_rfl
    · exact le_rfl
  have hU5 (third : Bool) (a : Fin 5→Fin N) : 0≤hatMatrixFiveActual F L third χ κ z B₀ a p := by
    unfold hatMatrixFiveActual hatMatrixProbeTuple hatMatrixActualWeight
    split_ifs
    · apply mul_nonneg (div_nonneg hq (sq_nonneg _))
      unfold matrixFiveAux matrixFiveWeight
      split_ifs <;> first | exact mul_nonneg (mul_nonneg (hΘ _ _) (hB _ _).1) (hnear _ _) | exact le_rfl
    · exact le_rfl
  let E := matrixSelectK N k A Λ₀ Λ₁
  have hE : A≤E := by
    unfold E matrixSelectK
    have : 0≤2*Real.exp 1*A := by positivity
    have : 0≤100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N/likelihoodScale N := by positivity
    linarith
  refine ⟨?_,?_,?_⟩
  · exact (hat_matrix_triple_selected F L χ p κ z B₀ S O3 (fun i hi=>hp.speed i (hS₀ hi)) hS3 hu hmask hU3).trans
      (hMass3.trans (mul_le_mul_of_nonneg_right hE (by positivity)))
  · exact (hat_matrix_four_selected F L χ p κ z B₀ S₀ S hp hS₀ hu hmask hU4).trans
      ((hMass4 S hS4).trans (mul_le_mul_of_nonneg_right hE (by positivity)))
  · intro third
    have Hl := hat_matrix_five_light_bound F L third χ P Bs T pad Cf cf Λ κ z B₀ hF hL hpad p S₀ S hS₀
      Λ₀ Λ₁ (A*(N*scTau N^3*L.I.h*dPlus L.I.h N)) k hΛ₀ hΛ₁ (by positivity) (by positivity)
      hp (fun i _=>hcap i) hFine hTr (hRaw.light third)
    have H := hat_matrix_five_selected F L third χ p κ z B₀ S₀ S hp hS₀ hu hmask (hU5 third)
    refine H.trans ?_
    have hprice : charge N/z^2≤charge N/(F.E.ε N)^2 :=
      div_le_div_of_nonneg_left hq (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hz.1 2)
    let x := N*scTau N^3*L.I.h*dPlus L.I.h N
    let t := Real.sqrt (L.I.h/likelihoodScale N)
    let qz := charge N/z^2
    let qe := charge N/(F.E.ε N)^2
    let K := 100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N
    have hx : 0≤x := by unfold x; positivity
    have ht : 0≤t := Real.sqrt_nonneg _
    have hqe : 0≤qe := by unfold qe; positivity
    have hK : 0≤K := by unfold K; positivity
    have hC : 0≤(1+2*Real.exp 1)*A := by positivity
    have hscalar : 2*Real.exp 1*(A*x)+2*(k:ℝ)*5*(5*(Λ₁*qz)*Λ₁*Λ₀*(Λ₀*(2*logScale N*t)))+A*x≤
        matrixSelectK N k A Λ₀ Λ₁*(x+likelihoodScale N*qe*t) := by
      calc
        _=(1+2*Real.exp 1)*A*x+K*qz*t := by unfold K; ring
        _≤(1+2*Real.exp 1)*A*x+K*qe*t := add_le_add_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice hK) ht) _
        _=(1+2*Real.exp 1)*A*x+(K/likelihoodScale N)*(likelihoodScale N*qe*t) := by field_simp [hp₀.ne']
        _≤_ := by
          unfold matrixSelectK K
          have H1 := mul_nonneg hC (show 0≤likelihoodScale N*qe*t by positivity)
          have H2 := mul_nonneg (show 0≤(100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N)/likelihoodScale N by positivity) hx
          nlinarith only [H1,H2]
    cases third
    · exact (add_le_add Hl (hMassh0 S hSh0)).trans hscalar
    · exact (add_le_add Hl (hMassh1 S hSh1)).trans hscalar

end ChaosF.Proofs
