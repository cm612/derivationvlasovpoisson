module
public import ChaosF.Section7.Proofs.MatrixRawSelect

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem matrix_W_radius {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z y : ℝ) (hκ : 0≤κ) (hz : 0<z) (hzy : z≤y) (hyz : y≤2*z) (i j : Fin N) :
    Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j≤
      4*Ww F L back Z (ypos F L back Z) κ y (Icc L.I.b L.T') i j := by
  have hy := hz.trans_le hzy
  have hq : 0≤charge N := by unfold charge; positivity
  unfold Ww
  by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  · have hf' : Fine F L back Z (ypos F L back Z) κ y (Icc L.I.b L.T') i j := by
      obtain ⟨hne,hsp,t,ht,hd⟩ := hf
      exact ⟨hne,hsp,t,ht,hd.trans (mul_le_mul_of_nonneg_left hzy hκ)⟩
    rw [ite_eq_left hf,ite_eq_left hf']
    have H := pow_le_pow_left₀ hy.le hyz 2
    rw [mul_pow] at H
    have H' := mul_le_mul_of_nonneg_left H hq
    field_simp [hz.ne',hy.ne']
    nlinarith only [H']
  · rw [ite_eq_right hf]
    split_ifs <;> positivity

theorem matrix_triple_weight_mono {V : Type*} [DecidableEq V] (S : Finset V)
    (W W' T : V→V→ℝ) (H : V→V→V→ℝ) (hT : ∀ i j,0≤T i j)
    (hH : ∀ i j k,0≤H i j k) (c : ℝ)
    (hW : ∀ i j,W i j≤c*W' i j) :
    matrixTripleSum S W T H≤c*matrixTripleSum S W' T H := by
  unfold matrixTripleSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro k _
  calc
    _≤(c*W' i j)*T i k*H i j k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW _ _) (hT _ _)) (hH _ _ _)
    _=_ := by ring

theorem matrix_probe_bounds_radius {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z y A : ℝ) (hκ : 0≤κ) (hz : 0<z) (hzy : z≤y) (hyz : y≤2*z)
    (S₀ S : Finset (Fin N)) (hT : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hB : ∀ i j,0≤L.I.Bker F.E back L.I.d (Z i) (Z j))
    (hD : ∀ i j,0≤bn F L back Z S₀ i j)
    (h : MatrixProbeBounds F L back Z κ y A S₀ S) :
    MatrixProbeBounds F L back Z κ z (4*A) S₀ S := by
  let W := fun r i j=>Ww F L back Z (ypos F L back Z) κ r (Icc L.I.b L.T') i j
  let T := Tw F L back Z (Icc F.α F.θ)
  have hW := matrix_W_radius F L back Z κ z y hκ hz hzy hyz
  refine ⟨?_,?_,?_⟩
  · exact (matrix_triple_weight_mono S (W z) (W y) T _ hT (fun i j k=>zero_le_one) 4 hW).trans
      ((mul_le_mul_of_nonneg_left h.triple (by norm_num)).trans_eq (by ring))
  · have H := matrix_triple_weight_mono S (W z) (W y) T
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ j l)
      hT (fun i j k=>Finset.sum_nonneg fun l _=>hD _ _) 4 hW
    exact H.trans ((mul_le_mul_of_nonneg_left h.four (by norm_num)).trans_eq (by ring))
  · intro b
    have H := matrix_triple_weight_mono S (W z) (W y) T
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
        L.I.Bker F.E back L.I.d (Z (if b then k else i)) (Z l)*bn F L back Z S₀ l n)
      hT (fun i j k=>Finset.sum_nonneg fun l _=>Finset.sum_nonneg fun n _=>mul_nonneg (hB _ _) (hD _ _)) 4 hW
    exact H.trans ((mul_le_mul_of_nonneg_left (h.five b) (by norm_num)).trans_eq (by ring))

theorem matrix_probe_bounds_mono {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z A A' : ℝ) (hA : A≤A') (hN : 2≤N) (hh : 0<L.I.h) (S₀ S : Finset (Fin N))
    (h : MatrixProbeBounds F L back Z κ z A S₀ S) :
    MatrixProbeBounds F L back Z κ z A' S₀ S := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hq : 0≤charge N := by unfold charge; positivity
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  exact ⟨h.triple.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    h.four.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    fun b=>(h.five b).trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩

end ChaosF.Proofs
