module

public import ChaosF.Section7.Proofs.PthExcessBound
public import ChaosF.Section7.Proofs.PthExcessSum
public import ChaosF.Section7.Proofs.PthExcessShells

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

noncomputable def pth_excess_shellCost (C G Λ : ℝ) (n : ℝ) :=
  C * G * (10 * (Λ + Λ^2) * (powScale (-2000) N * (likelihoodScale N * L.I.h))) +
    (3 * C) * (Λ * (2 * (powScale (-100) N * (likelihoodScale N * L.I.h)))) +
    (3 * C * Λ) * (110592 * n * Λ^2 *
      (sStar2 F.E N + N * L.h'^3 * scTau N * scRho N * (L.h'/scTau N)))

theorem pth_excess_aggregate (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hn : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : 0 < L.h') (hh₁ : L.I.h ≤ L.h')
    (hs : L.h' ≤ 1 / 20) (hcf : Cf * (4 * L.h') ≤ 1 / 16)
    (hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N:ℝ))
    (hc : (N : ℝ)^(-c₀) ≤ 1/8)
    (hΛ : 0 ≤ Λ₀) (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hdSc : L.I.d ≤ scD N)
    (b : Bool)
    (hdw : ∀ r ∈ S, ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j))
    (D : ℝ) (hD : 0 ≤ D)
    (hdev : DevBound F L b (Z (L.I.from' b)) D S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0))
    (hP : P.Ok) (K e : ℝ) (he : 0 ≤ e) (hg : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (C : ℝ) (hω : LipschitzWith (Real.toNNReal C) F.P.ωm)
    (C₀ : Finset Pos)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C₀, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C₀, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (hh₀ : L.I.h ≤ 1) (hr : scRf N ≤ L.I.h) (hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N^2 + Cf ≤ logScale N^3/8) (hM : 8 ≤ logScale N^3)
    (hΛ₁ : 0 ≤ Λ₁) (hC : 0 < C)
    (hK : 1 ≤ K) (hm : (L.h'/L.I.h)^3 * (L.h'/scTau N) ≤ 1)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hvis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j →
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤ 20 * scRf N) :
    let X := Z (L.I.from' b)
    let W := Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')
    pth_total S (fun i j => RegPair F L Z K e S i j ∧ 0 < S7.mk F L Z b i j)
      (fun i j => W i j * ∑ k ∈ (S.erase i).erase j, pth_excess_delta F L Z i k) ≤
    pth_excess_shellCost F L C (pth_excess_coef N Cf Λ₀ D) Λ₁ C₀.card := by
  intro X W
  let Q := fun i j => RegPair F L Z K e S i j ∧ 0 < S7.mk F L Z b i j
  let J := fun i j => scRdir N ≤ L.I.pr F.E b (X i) (X j)
  let H := pth_excess_near L X C₀
  let G := pth_excess_coef N Cf Λ₀ D
  let g := pth_excess_good F L b X S₀ S
  let d := pth_excess_bad F L b X S₀ S
  let r := L.h' / scTau N
  have hβ := (hF b).env.data.C_pos
  have hl := zero_le_one.trans (st_logScale_one hn)
  have hG : 0 ≤ G := by unfold G pth_excess_coef pth_excess_A; positivity
  have hr₀ : 0 ≤ r := div_nonneg hh'.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hz₀ := (show 0 < F.E.ε N from Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega)) _).trans_le hz.1
  have hw (i j) : 0 ≤ W i j := by unfold W Uw charge; split <;> positivity
  have hdir : 0 ≤ scRdir N := by unfold scRdir scRf powScale; positivity
  have h₁ := pth_excess_sum F L b X (yv F L Z U b) κ Λ₁ S₀ S hn h.ok.level ht hh hh' hd hΛ₁
    (h.tests b).mark (h.tests b).visits (h.tests b).sub z hz
  have h₂ := pth_excess_slow_sum F L b X (yv F L Z U b) κ Λ₁ S₀ S hn h.ok.level ht hh hh' hd hΛ₁
    (h.tests b).mark (h.tests b).visits (h.tests b).sub z hz
  have h₃ := pth_excess_near_sum F L b X (yv F L Z U b) κ Λ₁ S (h.tests b).visits hΛ₁
    z hz hz₀ hvis hn hh hh₁ C₀ hm
  have hnear : pth_total S Q (fun i j => if H i then W i j else 0) ≤
      pth_total S (fun i _ => H i) W := by
    refine le_trans (pth_total_restrict S Q (fun _ _ => True) _
      (fun _ _ _ => trivial) (fun i _ j _ _ _ => by split; exact hw i j; exact le_rfl)) ?_
    simp only [pth_total, Finset.sum_filter, ite_true]
    exact le_rfl
  calc
    _ ≤ pth_total S Q (fun i j =>
        C * G * (W i j * g i j) + (3*C*r) * (W i j * d i j) +
        (3*C*Λ₁*r) * (if H i then W i j else 0)) := by
      apply pth_total_mono
      intro i hi j hj hij hq
      have h₀ := pth_excess_bound F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf hsize hc
        hΛ hd hed hdD hdSc b hdw D hD hdev hP K e he hg C hω
        C₀ hcov hh₀ hr hδ hlog hM hΛ₁ hC
        i j hi hq.1 hq.2
      refine (mul_le_mul_of_nonneg_left h₀ (hw i j)).trans_eq ?_
      change W i j * (C * G * g i j + C * (3 * r) * d i j +
        C * (3 * r) * Λ₁ * (if H i then 1 else 0)) = _
      split <;> ring
    _ ≤ _ := by
      rw [pth_total_add, pth_total_add, pth_total_mul, pth_total_mul, pth_total_mul]
      unfold pth_excess_shellCost
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine mul_le_mul_of_nonneg_left ((pth_total_restrict S Q J _ ?_ ?_).trans h₁) (by positivity)
        · exact fun i j hq => (le_mul_of_one_le_left hdir hK).trans (hq.1.direct b)
        · exact fun i _ j _ _ _ => mul_nonneg (hw i j) (Finset.sum_nonneg fun k _ =>
            pth_excess_price_nonneg F L b X S₀ ht hh hh' hd hn i k)
      · rw [mul_assoc (3*C)]
        refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
          (pth_total_restrict S Q (fun _ _ => True) _ (fun _ _ _ => trivial) ?_) hr₀) h₂) (by positivity)
        intro i _ j _ _ _
        exact mul_nonneg (hw i j) (by unfold d pth_excess_bad; split <;> positivity)
      · rw [mul_assoc (3*C*Λ₁)]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hnear hr₀).trans h₃)
          (by positivity)

end ChaosF.Proofs
