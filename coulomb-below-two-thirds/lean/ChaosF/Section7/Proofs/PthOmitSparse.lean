module

public import ChaosF.Section7.Proofs.PthCompareSum

/-! # Removing pairs with large individual weight in a tube -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))

def pth_omit_sparse (H : Fin N → Prop) (D : ℝ) (i j : Fin N) : Prop :=
  H i ∧ ∃ z ∈ Icc (F.E.ε N) (scRho N), D ≤ charge N / z^2 ∧
    Fine F L b X y κ z (Icc L.I.b L.T') i j

def pth_omit_test (H : Fin N → Prop) (A D : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), pth_total S (fun i _ => H i)
    (Ww F L b X y κ z (Icc L.I.b L.T')) ≤ A * (charge N / z^2 + D)

theorem pth_omit_dense {H : Fin N → Prop} {A D : ℝ}
    (h : pth_omit_test F L b X y κ S H A D) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (Q : Fin N → Fin N → Prop)
    (hQ : ∀ i j, Q i j → ¬ pth_omit_sparse F L b X y κ H D i j)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S (fun i j => Q i j ∧ H i) (Ww F L b X y κ z (Icc L.I.b L.T')) ≤ 2*A*D := by
  by_cases hs : D ≤ charge N / z^2
  · refine (pth_total_mono S _ _ (fun _ _ => 0) ?_).trans ?_
    · intro i _ j _ _ hp
      have hf : ¬ Fine F L b X y κ z (Icc L.I.b L.T') i j :=
        fun hf => hQ i j hp.1 ⟨hp.2,z,hz,hs,hf⟩
      rw [Ww,ite_eq_right hf]
    · simp only [pth_total,Finset.sum_const_zero]
      positivity
  · refine (pth_total_restrict S _ (fun i _ => H i) _ (fun i j hp => hp.2) ?_).trans
      ((h z hz).trans ?_)
    · intro i _ j _ _ _
      unfold Ww charge
      split <;> positivity
    · exact (mul_le_mul_of_nonneg_left (add_le_add (le_of_not_ge hs) le_rfl) hA).trans_eq (by ring)

theorem pth_omit_sparse_count {H : Fin N → Prop} {A D : ℝ}
    (h : pth_omit_test F L b X y κ S H A D) (hA : 0 ≤ A) (hD : 0 < D)
    (hκ : 0 ≤ κ) (hε : 0 < F.E.ε N) (hq : 0 < charge N) :
    pth_total S (pth_omit_sparse F L b X y κ H D) (fun _ _ => 1) ≤ 2*A := by
  let z := min (scRho N) (Real.sqrt (charge N / D))
  have hle (r : ℝ) (hr : r ∈ Icc (F.E.ε N) (scRho N)) (hd : D ≤ charge N / r^2) :
      r ≤ z := by
    refine le_min hr.2 ?_
    have hr₀ := hε.trans_le hr.1
    have hsq : r^2 ≤ charge N / D := by
      rw [le_div_iff₀ hD,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hd
    exact (Real.sqrt_sq hr₀.le).symm.le.trans (Real.sqrt_le_sqrt hsq)
  let R := pth_omit_sparse F L b X y κ H D
  by_cases hl : F.E.ε N ≤ z
  swap
  · have hn (i j) : ¬ R i j := by
      rintro ⟨_,r,hr,hd,_⟩
      exact hl (hr.1.trans (hle r hr hd))
    change pth_total S R _ ≤ _
    simp [pth_total,hn]
    positivity
  have hz := hε.trans_le hl
  have hz' : z^2 ≤ charge N / D := by
    refine (pow_le_pow_left₀ hz.le (min_le_right _ _) 2).trans_eq ?_
    exact Real.sq_sqrt (by positivity)
  have hd : D ≤ charge N / z^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ hD).mp hz'
  let W := Ww F L b X y κ z (Icc L.I.b L.T')
  have hm : pth_total S R (fun _ _ => charge N / z^2 * 1) ≤ pth_total S R W := by
    refine pth_total_mono S R _ W ?_
    intro i _ j _ _ hij
    obtain ⟨_,r,hr,hdr,hn,hv,t,ht,ht'⟩ := hij
    have hf : Fine F L b X y κ z (Icc L.I.b L.T') i j :=
      ⟨hn,hv,t,ht,ht'.trans (mul_le_mul_of_nonneg_left (hle r hr hdr) hκ)⟩
    unfold W Ww
    rw [ite_eq_left hf,mul_one]
  rw [pth_total_mul S R (fun _ _ => 1)] at hm
  refine le_of_mul_le_mul_left (hm.trans ?_) (by positivity : 0 < charge N / z^2)
  refine (pth_total_restrict S R (fun i _ => H i) W (fun i j h => h.1) ?_).trans
    ((h z ⟨hl,min_le_left _ _⟩).trans ?_)
  · intro i _ j _ _ _
    unfold W Ww
    split <;> positivity
  · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hA).trans_eq (by ring)

end ChaosF.Proofs
