module

public import ChaosF.Section7.Proofs.PthExcessOuter
public import ChaosF.Section7.Proofs.PthExcessInner
public import ChaosF.Section7.Proofs.PthExcessSupport

/-! # One marker factor away from slow visits and omitted paths -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

noncomputable def pth_excess_coef (N : ℕ) (Cf Λ₀ D : ℝ) :=
  2 * pth_excess_A N Cf Λ₀ + 16 * (1 + Real.exp (max 1 Cf)) * D * logScale N ^ 2

theorem pth_excess_clean (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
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
    (i j : Fin N) (hi : i ∈ S) (hreg : RegPair F L Z K e S i j)
    (hm : 0 < S7.mk F L Z b i j) (k : Fin N) (hk : k ∈ (S.erase i).erase j)
    (hclear : pth_excess_clear F L Z S₀ i ∧ pth_excess_clear F L Z S₀ k)
    (hslow : L.Outer → ¬ (SlowAt F L b (Z (L.I.from' b)) S₀ i ∨
      SlowAt F L b (Z (L.I.from' b)) S₀ k)) :
    pth_excess_delta F L Z i k ≤ C * pth_excess_coef N Cf Λ₀ D *
      pth_excess_priceAt F L b (Z (L.I.from' b)) S₀ i k := by
  let X := Z (L.I.from' b)
  obtain ⟨hkj,hki,hkS⟩ := (Finset.mem_erase.mp hk).imp_right Finset.mem_erase.mp
  have hk' : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩⟩
  have hp : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hl := zero_le_one.trans (st_logScale_one hn)
  have hf := (hF b).env.data.C_pos
  have hA : 0 ≤ pth_excess_A N Cf Λ₀ := by unfold pth_excess_A; positivity
  have hB := pth_excess_price_nonneg F L b X S₀ ht hh hh' hd hn i k
  rw [mul_assoc]
  refine pth_excess_lipschitz F L Z hn hp h.ok hω i k _ (mul_nonneg
    (by unfold pth_excess_coef; positivity) hB) ?_
  intro t ht' hem a ha
  rw [mul_left_comm]
  unfold pth_excess_coef
  rcases h.ok.level with ho|hI
  · have hD' : scD N ≤ L.I.h := by
      rw [ho.1]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
        (by norm_num [eta])
    obtain ⟨hclose,hδ⟩ := pth_excess_transfer F L Z P Bs T pad Cf cf _ hn (hF false) h.ok h.sol
      S K e he hg i j hreg k hk a b t ht' ha
    have he' : 6 * e ≤ 1 := by
      linarith [mul_nonneg (Real.exp_pos (max 1 Cf)).le he]
    refine le_trans (pth_excess_outer F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf
      hsize hc ho hΛ hd hed hdD hdSc hD' b hdw i k hi hkS hki.symm t ht' hem
      hclear.1 (fun h' => hslow ho (.inl h')) hclear.2 (fun h' => hslow ho (.inr h'))
      (hδ.trans (mul_le_of_le_one_left hR.le he')) hclose ?_) ?_
    · intro u hu
      exact le_trans (by linarith : scRf N ≤ 3 * scRf N)
        (pth_step_marker F L Z P Bs T pad Cf cf _ hn b (hF b) hP h.ok hm hk' u hu).le
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg hR.le hB)
  · have hpr := (pth_excess_price F L Z P Bs T pad Cf cf Λ₀ hn b (hF b) hP h.ok hm hk').1
    exact (pth_excess_inner F L Z P Bs T pad Cf cf Λ₀ hn (hF false) h.ok h.sol hI b S₀ D hD hdev
      i k ((h.tests b).sub hi) ((h.tests b).sub hkS) hki.symm t ht' hem hpr
      ((h.tests b).visits.speed i hi) ((h.tests b).visits.speed k hkS)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (mul_nonneg hR.le hB))

end ChaosF.Proofs
