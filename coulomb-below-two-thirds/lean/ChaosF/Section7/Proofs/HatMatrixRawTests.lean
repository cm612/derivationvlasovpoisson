module
public import ChaosF.Section7.Proofs.HatMatrixGridConfidence
public import ChaosF.Section7.Proofs.HatMatrixFourNearEvent
public import ChaosF.Section7.Proofs.HatMatrixLightEvent
public import ChaosF.Section7.Proofs.MatrixDeterministic
public import ChaosF.Section7.Proofs.MatrixGridConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def hatMatrixRawTriple {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop :=
  ∃ O : Finset (Fin N),(O.card:ℝ)≤3*(2*Real.exp 1+6)*k ∧
    ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),hatMatrixTripleActual F L χ κ z B₀ a p≤A*(N*scTau N^3)

def hatMatrixRawFour {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop :=
  ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2)→
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))*(4*(2*Real.exp 1+8)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.near F.E false ((shift p.1 p.2) (a 0)) ((shift p.1 p.2) (a 3)))),
        hatMatrixFourActual F L χ κ z B₀ a p≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)

def hatMatrixRawHeavy {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop :=
  ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2)→
    (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d ((shift p.1 p.2) i) ((shift p.1 p.2) l))≤Λ₀)→
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))) ∧
        (a 3≠a 4 ∧ L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))),
        hatMatrixFiveActual F L third χ κ z B₀ a p≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)

def hatMatrixRawLight {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop :=
  ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*hatMatrixFiveActual F L third χ κ z B₀ a p≤J)→
    ∑ a,w a*hatMatrixFiveActual F L third χ κ z B₀ a p≤2*Real.exp 1*(A*(N*scTau N^3*L.I.h*dPlus L.I.h N))+2*(k:ℝ)*5*J

structure HatMatrixRawTests {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (κ z A B₀ : ℝ) (k : ℕ) (p : Config N×(Fin N→Pos)) : Prop where
  triple : hatMatrixRawTriple F L χ κ z A B₀ k p
  four : hatMatrixRawFour F L χ κ z A B₀ k p
  heavy : ∀ third,hatMatrixRawHeavy F L third χ κ z A B₀ k p
  light : ∀ third,hatMatrixRawLight F L third χ κ z A B₀ k p

set_option maxHeartbeats 800000 in
theorem hat_matrix_raw_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N)  ,N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := curJointLaw F N L.I.a
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧
        ∀ p∈G,HatMatrixRawTests F L χ κ z (C*logScale N^m) ((250000/gz 2 N)*(Cc*logScale N^mc)) k p := by
  obtain ⟨C3,hC3,N3,h3⟩ := hat_matrix_triple_test P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  obtain ⟨C4,hC4,m4,N4,h4⟩ := hat_matrix_four_near_event P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  obtain ⟨Ch,hCh,mh,Nh,hheavy⟩ := hat_matrix_five_heavy_event P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  obtain ⟨Clt,hClt,mlt,Nl,hlight⟩ := hat_matrix_five_test P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  let C := 1+(2*Real.exp 1+6)*C3+(2*Real.exp 1+8)*C4+(2*Real.exp 1+10)*Ch+Clt
  let m := 3+m4+mh+mlt
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,m,N3+N4+Nh+Nl,?_⟩
  intro F N L hN hF hOut hpad z hz k hk μ
  have hL := hOut.1
  let B₀ := (250000/gz 2 N)*(Cc*logScale N^mc)
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hlog := prc_logScale_ge_one hF.two
  let A := C*logScale N^m
  have hA3 : (2*Real.exp 1+6)*(C3*logScale N^3)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+8)*C4 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity,hClt.le]
  have hA4 : (2*Real.exp 1+8)*(C4*logScale N^m4)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity,hClt.le]
  have hAh : (2*Real.exp 1+10)*(Ch*logScale N^mh)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+8)*C4 by positivity,hClt.le]
  have hAl : Clt*logScale N^mlt≤A := by
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+8)*C4 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity]
  have hT3 : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ p∈G,hatMatrixRawTriple F L χ κ z A B₀ k p := by
    obtain ⟨G,hGm,hGp,hG⟩ := h3 F N L (by omega) hF hOut hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ
    exact ⟨O,hO,hMass.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hA3 (by positivity))⟩
  have hT4 : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ p∈G,hatMatrixRawFour F L χ κ z A B₀ k p := by
    obtain ⟨G,hGm,hGp,hG⟩ := h4 F N L (by omega) hF hOut hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ S₀ Λ₀ hp=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ S₀ Λ₀ hp
    exact ⟨O,hO,fun S hS=>(hMass S hS).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hA4 (by positivity))⟩
  have hTh (third : Bool) : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ p∈G,hatMatrixRawHeavy F L third χ κ z A B₀ k p := by
    obtain ⟨G,hGm,hGp,hG⟩ := hheavy F N L third (by omega) hF hOut hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ S₀ Λ₀ hp hcap=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ S₀ Λ₀ hp hcap
    exact ⟨O,hO,fun S hS=>(hMass S hS).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hAh (by positivity))⟩
  have hTl (third : Bool) : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ p∈G,hatMatrixRawLight F L third χ κ z A B₀ k p := by
    obtain ⟨G,hGm,hGp,hG⟩ := hlight F N L third (by omega) hF hOut hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ w hw J hJ hj=>(hG Z hZ w hw J hJ hj).trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAl (by positivity)) (by positivity)) _
  let Q : Fin 6→(Config N×(Fin N→Pos))→Prop := ![hatMatrixRawTriple F L χ κ z A B₀ k,hatMatrixRawFour F L χ κ z A B₀ k,
    hatMatrixRawHeavy F L false χ κ z A B₀ k,hatMatrixRawHeavy F L true χ κ z A B₀ k,
    hatMatrixRawLight F L false χ κ z A B₀ k,hatMatrixRawLight F L true χ κ z A B₀ k]
  have hQ (i : Fin 6) : ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,Q i Z := by
    fin_cases i <;> first | exact hT3 | exact hT4 | exact hTh false | exact hTh true | exact hTl false | exact hTl true
  obtain ⟨G,hGm,hGp,hG⟩ := hat_matrix_six_tests μ k Q hQ
  exact ⟨G,hGm,hGp,fun Z hZ=>⟨hG Z hZ 0,hG Z hZ 1,fun b=>by cases b; exact hG Z hZ 2; exact hG Z hZ 3,
    fun b=>by cases b; exact hG Z hZ 4; exact hG Z hZ 5⟩⟩

end ChaosF.Proofs
