module

public import ChaosF.Section7.Proofs.PthExcessAggregate
public import ChaosF.Section7.Proofs.PthExcessHit
public import ChaosF.Section7.Proofs.PthExcessBoth
public import ChaosF.Section7.Proofs.PthMultHitsCost
public import ChaosF.Section7.Proofs.PthMultOmitted
public import ChaosF.Section7.Proofs.PthShortFine

/-! # Marker excess at one restart -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

theorem pth_excess_fixed (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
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
    (hrτ : 5 * scRf N ≤ scTau N)
    (hff : N * scTau N * (5 * scRf N)^2 * ff N ≤ 1)
    (hκ : 2 ≤ κ) (hκρ : κ * scRho N ≤ scRf N)
    (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (hQ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z false i j →
      ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N) :
    pth_total S (RegPair F L Z K e S) (pth_mark_cost F L Z U b) ≤
      2 * (A * (8 * logScale N) * (8 * (1 + |Cf|) * Λ₁^2 * L.I.P * (Λ₁ * sStar2 F.E N)) +
        A * (8 * logScale N) * pth_excess_shellCost F L C (pth_excess_coef N Cf Λ₀ D) Λ₁ C₀.card) := by
  have hp : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hρ : scRho N ≤ scRf N := (le_mul_of_one_le_left
    (show 0 ≤ scRho N from Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith : 1 ≤ κ)).trans hκρ
  obtain ⟨u,hu,hhit⟩ := pth_excess_hit F L Z P Bs T pad Cf cf Λ₀ hn hF h.ok h.sol e he hg b
  let H := pth_mult_near F L Z b S (5 * scRf N) u
  have hvis (z) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (i) (hi : i ∈ S) (j) (hj : j ∈ S)
      (hij : i ≠ j) (hv : Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j) :
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤ 20 * scRf N :=
    pth_short_fine F L Z U P Bs T pad Cf cf Λ₀ κ hP hF h.ok hρ (by linarith)
      hκρ b i j (hQ i hi j hj hij) z hz.2 hv
  refine pth_excess_both F L Z U S b κ K e A _ hp h.ok hw H ?_ ?_
  · intro i j hj k hk hpos
    obtain ⟨t,ht',_,a,ha⟩ := pth_excess_witness F L Z hn hp h.ok i k hpos
    exact ⟨a,k,Finset.mem_compl.mpr hk,hhit i k hj.small.1 a t ht' ha⟩
  · intro f _ hf
    have hs' : N * scTau N * (5 * scRf N)^2 * ff N * min 1 (u^4) ≤ 1 :=
      (mul_le_of_le_one_right (by unfold ff scTau scRf powScale; positivity)
        (min_le_left _ _)).trans hff
    refine add_le_add (pth_mult_hits_cost F L b _ _ κ Λ₁ A S hn (hF b).env.beta hΛ₁ hA
      (h.tests b).visits hvis f hf H _ (fun _ _ _ _ h' => h') _
      (pth_mult_omitted F L Z U P Bs T pad Cf cf hn hF h hΛ₁ hh b _ u
        (by linarith : scRf N ≤ 5 * scRf N) hrτ hu hs')) ?_
    exact pth_excess_shells F L b _ _ κ A _ S hn (hF b).env.beta hA _
      (fun i j => ∑ k ∈ (S.erase i).erase j, pth_excess_delta F L Z i k)
      (fun i j => Finset.sum_nonneg fun k _ => abs_nonneg _) f hf fun z hz =>
        pth_excess_aggregate F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf hsize hc
          hΛ hd hed hdD hdSc b hdw D hD hdev hP K e he hg C hω
          C₀ hcov hh₀ hr hδ hlog hM hΛ₁ hC
          hK hm z hz (hvis z hz)

end ChaosF.Proofs
