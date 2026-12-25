module

public import ChaosF.Section7.Proofs.PthPropApply
public import ChaosF.Section7.Proofs.PthInnerTw

/-! # `sg:error` (L8450-8875): the deterministic weighted sum for one restart -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ Λ₁ c d M : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ}

/-- The tail of the impulse and the positive row of one label. -/
noncomputable def ers_tail (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    (b : Bool) (i : Fin N) : ℝ :=
  max 0 (‖jimp F L χ (L.I.from' b) (Z (L.I.from' b)) i‖ - T0 L) + Drow F L b (Z (L.I.from' b)) i

/-- The near edges below `Λ r`. -/
noncomputable def ers_near (F : Pred) (L : Restart N) (Z : ℝ → Config N) (b : Bool) (Λ : ℝ)
    (S₀ : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) l) ≤ Λ * rr L),
    bn F L b (Z (L.I.from' b)) S₀ i l

/-- The step matrix term cut at `r`. -/
noncomputable def ers_mat (F : Pred) (L : Restart N) (Z : ℝ → Config N) (b : Bool)
    (S₀ : Finset (Fin N)) (i : Fin N) : ℝ :=
  matT F L b (Z (L.I.from' b)) (rr L) S₀ (pth_prop_sl F L Z S₀) i

/-- The part of the step error which is controlled by the tests of one array. -/
noncomputable def ers_A (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ) (b : Bool)
    (Λ : ℝ) (S₀ : Finset (Fin N)) (i : Fin N) : ℝ :=
  ers_tail F L Z χ b i + L.I.h * scRf N + ers_near F L Z b Λ S₀ i + ers_mat F L Z b S₀ i

theorem ers_t_nonneg (b : Bool) (J : Set ℝ) (hn : 2 ≤ N) (i k : Fin N) :
    0 ≤ Tw F L b (Z (L.I.from' b)) J i k :=
  le_min zero_le_one (matching_Bw_nonneg _ _ _ _ _ _)

theorem ers_W_nonneg (b : Bool) (z : ℝ) (hn : 2 ≤ N) (hz : F.E.ε N ≤ z) (i j : Fin N) :
    0 ≤ pth_W F L Z U κ b z i j := by
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz₀ : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hn₀ _) hz
  unfold pth_W Ww charge
  split <;> positivity

theorem ers_rr_nonneg (hh : 0 ≤ L.I.h) : 0 ≤ rr L := by
  unfold rr dPlus scLam powScale
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem ers_Drow_nonneg (b : Bool) (X : Config N) (hab : L.I.a ≤ L.I.b) (hh : 0 ≤ L.I.h) (i : Fin N) :
    0 ≤ Drow F L b X i := by
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hr := ers_rr_nonneg (L := L) hh
  unfold Drow
  refine mul_nonneg (mul_nonneg hR (by unfold charge; positivity)) (Finset.sum_nonneg fun l _ => ?_)
  exact intervalIntegral.integral_nonneg hab fun u _ =>
    inv_nonneg.2 (pow_nonneg (add_nonneg hr (norm_nonneg _)) _)

theorem ers_sl_nonneg (i : Fin N) : 0 ≤ pth_prop_sl F L Z S₀ i := by
  unfold pth_prop_sl
  split
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨p, _, rfl⟩
    exact norm_nonneg _
  · exact le_rfl

theorem ers_tail_nonneg (b : Bool) (hab : L.I.a ≤ L.I.b) (hh : 0 ≤ L.I.h) (i : Fin N) :
    0 ≤ ers_tail F L Z χ b i :=
  add_nonneg (le_max_left _ _) (ers_Drow_nonneg b _ hab hh i)

theorem ers_near_nonneg (b : Bool) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hn : 2 ≤ N) (i : Fin N) :
    0 ≤ ers_near F L Z b Λ S₀ i :=
  Finset.sum_nonneg fun _ _ => pth_prop_bn_nonneg F L b _ S₀ ht hh hn _ _

theorem ers_mat_nonneg (b : Bool) (hab : L.I.a ≤ L.I.b) (hh : 0 ≤ L.I.h) (i : Fin N) :
    0 ≤ ers_mat F L Z b S₀ i := by
  unfold ers_mat matT
  refine mul_nonneg (sq_nonneg _) (add_nonneg (ers_sl_nonneg i) (Finset.sum_nonneg fun l _ => ?_))
  refine mul_nonneg ?_ (add_nonneg (ers_sl_nonneg i) (ers_sl_nonneg l))
  unfold Step.Bker
  refine mul_nonneg (div_nonneg (by unfold charge; positivity) hh)
    (intervalIntegral.integral_nonneg hab fun u _ => ?_)
  exact inv_nonneg.2 (pow_nonneg (le_trans (norm_nonneg _) (le_max_right _ _)) _)

/-- `∑_{(i,j) ∈ R} W_{ij} ∑_{k ≠ i,j} T_{ik} f_{ijk}`. -/
noncomputable def ers_sum (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ : ℝ) (b : Bool) (z : ℝ) (S : Finset (Fin N)) (R : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  pth_total S R fun i j => pth_W F L Z U κ b z i j *
    ∑ k ∈ (S.erase i).erase j, Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k * f i j k

theorem ers_sum_add (b : Bool) (z : ℝ) (R : Fin N → Fin N → Prop) (f g : Fin N → Fin N → Fin N → ℝ) :
    ers_sum F L Z U κ b z S R (fun i j k => f i j k + g i j k) =
      ers_sum F L Z U κ b z S R f + ers_sum F L Z U κ b z S R g := by
  simp only [ers_sum, pth_total, mul_add, Finset.sum_add_distrib]

/-- A nonnegative sum over `R` is at most the sum over a larger condition. -/
theorem ers_sum_le (b : Bool) (z : ℝ) (hn : 2 ≤ N) (hz : F.E.ε N ≤ z) (R R' : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → Fin N → ℝ) (hR : ∀ i j, R i j → R' i j)
    (hf : ∀ i j k, 0 ≤ f i j k) :
    ers_sum F L Z U κ b z S R f ≤ ers_sum F L Z U κ b z S R' f := by
  unfold ers_sum pth_total
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hR i j hj.2⟩
  · intro j _ _
    exact mul_nonneg (ers_W_nonneg b z hn hz i j)
      (Finset.sum_nonneg fun k _ => mul_nonneg (ers_t_nonneg b _ hn i k) (hf i j k))

/-- The four tests of `OutTests`, on the kept pairs. -/
theorem ers_out (b : Bool) (z : ℝ) (hn : 2 ≤ N) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (h : OutTests F L χ b (Z (L.I.from' b)) (yv F L Z U b) κ Λ c S₀ S)
    (hsub : S ⊆ S₀) (hdev : DevBound F L b (Z (L.I.from' b)) Λ S₀ (pth_prop_sl F L Z S₀))
    (R : Fin N → Fin N → Prop)
    (hR : ∀ i j, R i j → scRdir N ≤ L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    scTau N * ers_sum F L Z U κ b z S R (fun i _ k =>
      ers_A F L Z χ b Λ S₀ i + ers_A F L Z χ b Λ S₀ k) ≤ 5 * tiny L c := by
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hab := ht.order
  have hhR : 0 ≤ L.I.h * scRf N := mul_nonneg hh.le (by unfold scRf powScale; positivity)
  let RD := fun i j : Fin N => scRdir N ≤ L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)
  have h1 : scTau N * ers_sum F L Z U κ b z S R (fun i _ k =>
      ers_tail F L Z χ b i + ers_tail F L Z χ b k) ≤ tiny L c := by
    refine (mul_le_mul_of_nonneg_left (ers_sum_le b z hn hz.1 R (fun _ _ => True) _
      (fun _ _ _ => trivial) (fun i _ k => add_nonneg (ers_tail_nonneg b hab hh.le i)
        (ers_tail_nonneg b hab hh.le k))) hτ).trans (le_of_eq_of_le ?_ (h.tail z hz))
    unfold ers_sum pth_total pth_W ers_tail
    simp only [Finset.filter_true]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : scTau N * ers_sum F L Z U κ b z S R (fun _ _ _ => L.I.h * scRf N) ≤ tiny L c := by
    refine (mul_le_mul_of_nonneg_left (ers_sum_le b z hn hz.1 R (fun _ _ => True) _
      (fun _ _ _ => trivial) (fun _ _ _ => hhR)) hτ).trans (le_of_eq_of_le ?_ (h.const z hz))
    unfold ers_sum pth_total pth_W
    simp only [Finset.filter_true]
  have h3 : scTau N * ers_sum F L Z U κ b z S R (fun i _ k =>
      ers_near F L Z b Λ S₀ i + ers_near F L Z b Λ S₀ k) ≤ tiny L c := by
    exact (mul_le_mul_of_nonneg_left (ers_sum_le b z hn hz.1 R RD _ hR
      (fun i _ k => add_nonneg (ers_near_nonneg b ht hh hn i) (ers_near_nonneg b ht hh hn k))) hτ).trans
      (h.near z hz)
  have h4 : scTau N * ers_sum F L Z U κ b z S R (fun i _ k =>
      ers_mat F L Z b S₀ i + ers_mat F L Z b S₀ k) ≤ tiny L c := by
    exact (mul_le_mul_of_nonneg_left (ers_sum_le b z hn hz.1 R RD _ hR
      (fun i _ k => add_nonneg (ers_mat_nonneg b hab hh.le i) (ers_mat_nonneg b hab hh.le k))) hτ).trans
      (h.mat z hz _ hdev)
  have he : (fun i (_ : Fin N) k => ers_A F L Z χ b Λ S₀ i + ers_A F L Z χ b Λ S₀ k) =
      fun i (_ : Fin N) k => (ers_tail F L Z χ b i + ers_tail F L Z χ b k) +
        (L.I.h * scRf N) + (L.I.h * scRf N) +
        (ers_near F L Z b Λ S₀ i + ers_near F L Z b Λ S₀ k) +
        (ers_mat F L Z b S₀ i + ers_mat F L Z b S₀ k) := by
    funext i _ k
    unfold ers_A
    ring
  rw [he]
  simp only [ers_sum_add, mul_add]
  simp only [ers_sum_add, mul_add] at h1 h3 h4
  linarith only [h1, h2, h3, h4]

end ChaosF.Proofs
