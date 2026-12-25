module

public import ChaosF.Section9.Proofs.LngCCapResolution
public import ChaosF.Section9.Proofs.LngCCapSplit
public import ChaosF.Section9.Proofs.LngCTargetList

/-! The central and endpoint resolutions for the large speed regime. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

def lngC_cap_Windows {N : ℕ} (Q : Pm) (D : Block N) (H : Entries N) (m : ℕ)
    (t z U δ b : ℝ) : Prop :=
  ∀ (K Jb a α β : ℝ), 1 ≤ K → K ≤ sc (33/1000) N → sc δ N * (K * K ^ 2) ≤ sc z N →
    (Jb = K ∨ (K = 1 ∧ Jb = 0)) → 0 < a → a ≤ lngC_slabLen N z U →
    4 * a * (sc eW N / K) ≤ Q.Lv N * lngC_width N z U →
    K * (D.ε / sc eW N) ≤ a * max 1 U →
    0 ≤ α → α ≤ β → β ≤ t →
    3 * Jb * (D.ε / sc eW N) ≤ α ∧ β ≤ t - 3 * Jb * (D.ε / sc eW N) →
    β - α ≤ 2 * (sc z N * max 1 U) * a → lngC_cap_Fam Q D H z U m b α β

theorem lngC_cap_high {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (Q : Pm) (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad)
    (H : Entries N) (m : ℕ) {t z U δ b : ℝ} (ht : t ∈ Icc 0 D.tf)
    (hd : 0 < δ) (hdz : 3 * δ ≤ z) (hz : z ≤ 261/1000 + xD)
    (hLv : 4 * sc δ N ≤ Q.Lv N) (hfast : logScale N ^ 4 * sc eW N ≤ U)
    (hbar : ∀ J : ℝ, 1 ≤ J → J ≤ sc (33/1000) N →
      3 * J ^ 2 * (D.ε / sc eW N) ≤ sc (xT - z) N)
    (hb : 0 ≤ b) (hwin : lngC_cap_Windows Q D H m t z U δ b) :
    lngC_cap_Fam Q D H z U m (3*b) 0 t := by
  let J := sc (z/3 - δ) N
  let A := lngC_slabLen N z U
  let p := D.ε / sc eW N
  let r := 3 * J * p
  obtain ⟨hJ, hJup, hJcube, hw, hw'⟩ := lngC_cap_resolution hN Q hd hdz hz hLv hfast
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hA : 0 < A := lngC_slabLen_pos hN z U
  have hp : 0 < p := div_pos (block_eps_pos D hN) (lp_sc_pos (by exact_mod_cast hN) eW)
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : 0 < max 1 U := lt_max_of_lt_left one_pos
  have heq : A * max 1 U = sc (xT-z) N := div_mul_cancel₀ _ hm.ne'
  have hsize : r * J ≤ A * max 1 U := by
    rw [heq, show r * J = 3 * J ^ 2 * p by unfold r; ring]
    exact hbar J hJ hJup
  have hZ : 1 ≤ sc z N := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  have hjp : J * p ≤ r := by unfold r; nlinarith
  refine lngC_cap_split Q D hD hN hpad H z U m ht hr hb ?_ ?_
  · intro α β ha hab hbt hlen
    have hrA : r ≤ A / J * max 1 U := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
      exact hsize
    refine hwin 1 0 (A / J) α β le_rfl (hJ.trans hJup) ?_ (Or.inr ⟨rfl,rfl⟩)
      (div_pos hA hJ0) (div_le_self hA.le hJ) ?_ ?_ ha hab hbt ?_ ?_
    · rw [one_pow, one_mul, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    · rw [div_one]; exact hw'
    · rw [one_mul]
      exact (le_mul_of_one_le_left hp.le hJ).trans (hjp.trans hrA)
    · simpa using And.intro ha hbt
    · refine (hlen.trans hrA).trans ?_
      rw [← mul_assoc, mul_assoc, mul_comm (max 1 U)]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
  · intro hmid
    refine hwin J J A r (t-r) hJ hJup hJcube (Or.inl rfl) hA le_rfl hw ?_ hr hmid
      (sub_le_self _ hr) ⟨le_rfl,le_rfl⟩ ?_
    · exact hjp.trans ((le_mul_of_one_le_right hr hJ).trans hsize)
    · rw [show A = lngC_slabLen N z U by rfl, lngC_cap_span hN]
      linarith [ht.2,hD.range.2]

end ChaosF.Proofs
