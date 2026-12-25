module
public import ChaosF.Section7.Proofs.MatrixRowsSplit
public import ChaosF.Section7.Proofs.MatrixCoincidenceScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem matrix_restrict_sum {V : Type*} [DecidableEq V] (S H : Finset V) (f : V→ℝ)
    (hf : ∀ a∈H,a∉S→f a=0) :
    ∑ a∈H,f a=∑ a∈H∩S,f a := by
  rw [←Finset.filter_mem_eq_inter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hs : a∈S <;> simp [hs,hf a ha]

theorem matrix_restrict_erase {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (i j k : V) :
    ((Finset.univ.erase i).erase j).erase k ∩ S=((S.erase i).erase j).erase k := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem matrix_restrict_erase_four {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (i j k l : V) :
    (((Finset.univ.erase i).erase j).erase k).erase l ∩ S=(((S.erase i).erase j).erase k).erase l := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

theorem matrix_mask_expanded {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (B : V→V→ℝ) (H : V→ℝ) (i : V) (hi : i∈S) :
    ∑ j,matrixRowMask S B i j*H j=∑ j∈S.erase i,B i j*H j := by
  unfold matrixRowMask
  simp only [hi,true_and]
  simp_rw [ite_mul,zero_mul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem matrix_bker_row {V : Type*} [DecidableEq V] (S : Finset V) (B : V→V→ℝ)
    (M Λ : ℝ) (hM : 1≤M) (hB : ∀ i j,0≤B i j ∧ B i j≤M)
    (hcap : ∀ i∈S,∑ j∈S.erase i,min 1 (B i j)≤Λ) (i : V) (hi : i∈S) :
    ∑ j∈S.erase i,B i j≤M*Λ := by
  calc
    _≤∑ j∈S.erase i,M*min 1 (B i j) := by
      apply Finset.sum_le_sum
      intro j _
      rcases le_total (B i j) 1 with h|h
      · rw [min_eq_right h]
        exact le_mul_of_one_le_left (hB _ _).1 hM
      · rw [min_eq_left h,mul_one]
        exact (hB _ _).2
    _=_ := by rw [←Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (hcap i hi) (zero_le_one.trans hM)

set_option maxHeartbeats 800000 in
theorem matrix_pointwise_actual {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (Λ Λ₀ : ℝ) (hΛ : 0≤Λ) (hΛ₀ : 0≤Λ₀)
    (hp : L.I.Prices F.E back Λ₀ S₀ Z) (hh : 0<L.I.h) (hab : L.I.a≤L.I.b)
    (hM : 1≤charge N/L.I.d^3)
    (hB : ∀ i j,0≤L.I.Bker F.E back L.I.d (Z i) (Z j) ∧
      L.I.Bker F.E back L.I.d (Z i) (Z j)≤charge N/L.I.d^3)
    (hcap : ∀ i,∑ j∈S₀.erase i,min 1 (L.I.Bker F.E back L.I.d (Z i) (Z j))≤Λ₀)
    (ha0 : 0≤a0 L.I.d N)
    (sl : Fin N→ℝ) (hsl : DevBound F L back Z Λ S₀ sl)
    (i j k : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hk : k∈S₀)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (third : Bool) :
    let M := charge N/L.I.d^3
    let B := fun i j=>L.I.Bker F.E back L.I.d (Z i) (Z j)
    let D := bn F L back Z S₀
    let R := fun i=>∑ n,D i n
    let r := if third then k else i
    matT F L back Z L.I.d S₀ sl r≤L.I.h^2*Λ*((1+2*(M*Λ₀))* (L.I.h*(L.I.h+a0 L.I.d N))+
      (1+M*Λ₀+2*M)*(R i+R j+R k)+
      ∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,B r l*D l n) := by
  intro M B D R r
  let sl' := fun i=>if i∈S₀ then sl i else 0
  let B' := matrixRowMask S₀ B
  have hr : r=i∨r=k := by cases third <;> simp [r]
  have hrS : r∈S₀ := by rcases hr with h|h <;> rw [h] <;> assumption
  have hB' (i j : Fin N) : 0≤B' i j ∧ B' i j≤M := by
    unfold B' matrixRowMask
    split_ifs
    · exact hB _ _
    · exact ⟨le_rfl,zero_le_one.trans hM⟩
  have hK : 0≤M*Λ₀ := mul_nonneg (zero_le_one.trans hM) hΛ₀
  have hrow : ∀ i,∑ j,B' i j≤M*Λ₀ :=
    matrix_mask_row S₀ B _ hK (fun i hi=>matrix_bker_row S₀ B M Λ₀ hM hB (fun i _=>hcap i) i hi)
  have hD : ∀ i j,0≤D i j := matrix_bn_nonneg F L back Z S₀ hp hh hab
  have hDs : ∀ i j,D i j=D j i := matrix_bn_symm F L back Z S₀ hp
  have hsl' (i : Fin N) : sl' i≤Λ*(L.I.h*(L.I.h+a0 L.I.d N)+R i) := by
    unfold sl'
    split_ifs with hi
    · unfold R
      rw [matrix_bn_row F L back Z S₀ i]
      exact hsl.edges i hi
    · have hR : 0≤R i := Finset.sum_nonneg fun _ _=>hD _ _
      positivity
  have H := matrix_pointwise_expansion B' D sl' M (M*Λ₀) Λ (L.I.h*(L.I.h+a0 L.I.d N))
    (zero_le_one.trans hM) hK hΛ (by positivity) hB' hD hDs (matrix_bn_diag F L back Z S₀)
    hrow hsl' r i j k hr hij hik hjk
  have he : matT F L back Z L.I.d S₀ sl r=L.I.h^2*(sl' r+∑ l,B' r l*(sl' r+sl' l)) := by
    unfold matT B'
    rw [matrix_mask_expanded S₀ B _ r hrS]
    unfold sl' B
    rw [ite_eq_left hrS]
    congr 2
    apply Finset.sum_congr rfl
    intro l hl
    rw [ite_eq_left (Finset.mem_of_mem_erase hl)]
  rw [he]
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg L.I.h)
  let Q := ((Finset.univ.erase i).erase j).erase k
  have hdistinct : (∑ l∈Q,∑ n∈Q.erase l,B' r l*D l n)=
      ∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,B r l*D l n := by
    rw [matrix_restrict_sum S₀ Q _ (fun l hl hlS=>by
      have hzero : B' r l=0 := by unfold B' matrixRowMask; simp [Finset.mem_erase,hlS]
      simp [hzero]),matrix_restrict_erase]
    apply Finset.sum_congr rfl
    intro l hl
    have hlS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
    have hli := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).1
    have hlk := (Finset.mem_erase.mp hl).1
    have hlr : l≠r := by rcases hr with h|h <;> rw [h] <;> assumption
    rw [show B' r l=B r l by unfold B' matrixRowMask; simp [hrS,Finset.mem_erase,hlS,hlr],
      matrix_restrict_sum S₀ (Q.erase l) _ (fun n hn hnS=>by unfold D bn S7.Ne; simp [hnS]),
      matrix_restrict_erase_four]
  rw [mul_assoc]
  change _≤L.I.h^2*(Λ*((1+2*(M*Λ₀))* (L.I.h*(L.I.h+a0 L.I.d N))+
    (1+M*Λ₀+2*M)*(R i+R j+R k)+∑ l∈Q,∑ n∈Q.erase l,B' r l*D l n)) at H'
  rw [hdistinct] at H'
  exact H'

end ChaosF.Proofs
