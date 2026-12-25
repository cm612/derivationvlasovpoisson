module
public import ChaosF.Section7.Proofs.MatrixDeterministic
public import ChaosF.Section7.Proofs.MatrixGridConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def matrixRawTriple {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∃ O : Finset (Fin N),(O.card:ℝ)≤3*(2*Real.exp 1+6)*k ∧
    ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),matrixTripleActual F L back κ z a Z≤A*(N*scTau N^3)

def matrixRawFour {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))*(4*(2*Real.exp 1+8)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.near F.E back (Z (a 0)) (Z (a 3)))),
        matrixFourActual F L back κ z a Z≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)

def matrixRawHeavy {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),L.I.Prices F.E back Λ₀ S₀ Z→
    (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E back L.I.d (Z i) (Z l))≤Λ₀)→
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E back L.I.d (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
        (a 3≠a 4 ∧ L.I.near F.E back (Z (a 3)) (Z (a 4)))),
        matrixFiveActual F L back third κ z a Z≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N)

def matrixRawLight {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop :=
  ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*matrixFiveActual F L back third κ z a Z≤J)→
    ∑ a,w a*matrixFiveActual F L back third κ z a Z≤2*Real.exp 1*(A*(N*scTau N^3*L.I.h*dPlus L.I.h N))+2*(k:ℝ)*5*J

structure MatrixRawTests {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z A : ℝ) (k : ℕ) (Z : Config N) : Prop where
  triple : matrixRawTriple F L back κ z A k Z
  four : matrixRawFour F L back κ z A k Z
  heavy : ∀ third,matrixRawHeavy F L back third κ z A k Z
  light : ∀ third,matrixRawLight F L back third κ z A k Z

set_option maxHeartbeats 800000 in
theorem matrix_raw_tests (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,MatrixRawTests F L back κ z (C*logScale N^m) k Z := by
  obtain ⟨C3,hC3,N3,h3⟩ := matrix_triple_event P Bs T pad Cf cf κ hκ
  obtain ⟨C4,hC4,m4,N4,h4⟩ := matrix_four_near_event P Bs T pad Cf cf κ hκ
  obtain ⟨Ch,hCh,mh,Nh,hheavy⟩ := matrix_five_heavy_event P Bs T pad Cf cf κ hκ
  obtain ⟨Cl,hCl,ml,Nl,hlight⟩ := matrix_five_event P Bs T pad Cf cf κ hκ
  let C := 1+(2*Real.exp 1+6)*C3+(2*Real.exp 1+8)*C4+(2*Real.exp 1+10)*Ch+Cl
  let m := 3+m4+mh+ml
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,m,N3+N4+Nh+Nl,?_⟩
  intro F N L back Λ hN hF hL hpad z hz k hk μ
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
    linarith [show 0≤(2*Real.exp 1+8)*C4 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity,hCl.le]
  have hA4 : (2*Real.exp 1+8)*(C4*logScale N^m4)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity,hCl.le]
  have hAh : (2*Real.exp 1+10)*(Ch*logScale N^mh)≤A := by
    rw [←mul_assoc]
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+8)*C4 by positivity,hCl.le]
  have hAl : Cl*logScale N^ml≤A := by
    apply mul_le_mul _ (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
    unfold C
    linarith [show 0≤(2*Real.exp 1+6)*C3 by positivity,show 0≤(2*Real.exp 1+8)*C4 by positivity,show 0≤(2*Real.exp 1+10)*Ch by positivity]
  have hT3 : ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,matrixRawTriple F L back κ z A k Z := by
    obtain ⟨G,hGm,hGp,hG⟩ := h3 F N L back Λ (by omega) hF hL hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ
    exact ⟨O,hO,hMass.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hA3 (by positivity))⟩
  have hT4 : ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,matrixRawFour F L back κ z A k Z := by
    obtain ⟨G,hGm,hGp,hG⟩ := h4 F N L back Λ (by omega) hF hL hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ S₀ Λ₀ hp=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ S₀ Λ₀ hp
    exact ⟨O,hO,fun S hS=>(hMass S hS).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hA4 (by positivity))⟩
  have hTh (third : Bool) : ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,matrixRawHeavy F L back third κ z A k Z := by
    obtain ⟨G,hGm,hGp,hG⟩ := hheavy F N L back third Λ (by omega) hF hL hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ S₀ Λ₀ hp hcap=>?_⟩
    obtain ⟨O,hO,hMass⟩ := hG Z hZ S₀ Λ₀ hp hcap
    exact ⟨O,hO,fun S hS=>(hMass S hS).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hAh (by positivity))⟩
  have hTl (third : Bool) : ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,matrixRawLight F L back third κ z A k Z := by
    obtain ⟨G,hGm,hGp,hG⟩ := hlight F N L back third Λ (by omega) hF hL hpad z hz k hk
    refine ⟨G,hGm,hGp,fun Z hZ w hw J hJ hj=>(hG Z hZ w hw J hJ hj).trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAl (by positivity)) (by positivity)) _
  let Q : Fin 6→Config N→Prop := ![matrixRawTriple F L back κ z A k,matrixRawFour F L back κ z A k,
    matrixRawHeavy F L back false κ z A k,matrixRawHeavy F L back true κ z A k,
    matrixRawLight F L back false κ z A k,matrixRawLight F L back true κ z A k]
  have hQ (i : Fin 6) : ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,Q i Z := by
    fin_cases i <;> first | exact hT3 | exact hT4 | exact hTh false | exact hTh true | exact hTl false | exact hTl true
  obtain ⟨G,hGm,hGp,hG⟩ := matrix_six_tests μ k Q hQ
  exact ⟨G,hGm,hGp,fun Z hZ=>⟨hG Z hZ 0,hG Z hZ 1,fun b=>by cases b; exact hG Z hZ 2; exact hG Z hZ 3,
    fun b=>by cases b; exact hG Z hZ 4; exact hG Z hZ 5⟩⟩

end ChaosF.Proofs
