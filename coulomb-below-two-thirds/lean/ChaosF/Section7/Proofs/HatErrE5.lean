module

public import ChaosF.Section7.Proofs.HatErrE7
public import ChaosF.Section7.Proofs.HatErrE1
public import ChaosF.Section7.Proofs.HatErrE2
public import ChaosF.Section7.Proofs.HatErrD3
public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section4.Proofs.PointwisePairCosts
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.SquareExteriorSecant

/-! # hat_error piece (E5): the pairs `i l` with `l ∉ S₀` for back = true

Side hypotheses added (they hold in the situation of `hte_hat`): `InTime`, `0 < h`, `h ≤ 1`, `0 < ε`, `ε ≤ rr/16`,
`0 < rr ≤ dPlus`, `0 < d ≤ dPlus`, and `K scRf N ≤ rr` (`K` is the constant of the conclusion). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (E4) back = true, labels `l ∈ S₀`, `l ≠ i`. (a) secant part against the coarse array `Z a`: `h² B (dvv_i + dvv_l)`;
(b) shift part `Z a` against `Zh`: `C R q ∫ (r + |x^b_{il}|)^{-3}`, the summand of `Drow(true)`. -/
theorem hte_E5 (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → L.I.InTime F.E.T → 0 < L.I.h → L.I.h ≤ 1 → 0 < F.E.ε N → F.E.ε N ≤ rr L / 16 →
      0 < rr L → rr L ≤ dPlus L.I.h N → 0 < L.I.d → L.I.d ≤ dPlus L.I.h N → K * scRf N ≤ rr L →
      ∀ i ∈ S, ∀ l ∉ S₀, l ≠ i →
      (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖ ≤
        K * ((∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
            (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
            scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1‖) ^ 3)⁻¹)) := by
  obtain ⟨C, hC, hsec0⟩ := square_exterior_secant χ hχ
  have hCs : 0 < 1 + Real.exp (max 1 Cf) := by linarith [Real.exp_pos (max 1 Cf)]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 9216 * C * (1 + Real.exp (max 1 Cf)) + 4 * (1 + Real.exp (max 1 Cf)) + 1 :=
    ⟨_, rfl⟩
  have hCC := mul_pos hC hCs
  have hKpos : 0 < K := by rw [hKdef]; nlinarith
  have hK9 : 9216 * C * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith
  have hK1 : 1 + 864 * C * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith
  have hK4 : 4 * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith
  refine ⟨K, hKpos, 0, ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hF hLo hPD hξ hZa hU hI hh hh1 hε hεr hrr hrd hdpos hdd hKR i hi l hl hli
  have hE : F.E.Good pad Cf cf := (hF false).env
  have hsol : F.E.Solution Z := hPD.sol
  have hlen : L.I.b - L.I.a ≤ L.I.h := hPD.ok.len
  have hab := hI.order
  have ha := hI.start
  have hb := hI.stop
  have hεd : F.E.ε N ≤ rr L := by linarith
  have hR0 : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hK1' : 1 ≤ K := by nlinarith
  have hR_le : scRf N ≤ rr L := by nlinarith
  have hann : ∀ back, ∀ u ∈ Icc L.I.a L.I.b,
      dPlus L.I.h N ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ :=
    fun back u hu => hPD.annulus back i hi l hl u hu
  have hfarD : ∀ x : Pos, dPlus L.I.h N ≤ ‖x‖ →
      outForce χ F.E.ζ (F.E.ε N) L.I.d x = (‖x‖ ^ 3)⁻¹ • x := fun x hx => by
    rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) L.I.d hdpos x (by linarith), xt_coreForce_far hE.cut hε (by linarith)]
  have hfarR : ∀ x : Pos, dPlus L.I.h N ≤ ‖x‖ →
      outForce χ F.E.ζ (F.E.ε N) (rr L) x = (‖x‖ ^ 3)⁻¹ • x := fun x hx => by
    rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) (rr L) hrr x (by linarith), xt_coreForce_far hE.cut hε (by linarith)]
  have hΔBc : ContinuousOn (fun u => (L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol true i).2.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol true l).2.fst)
  have hΔAc : ContinuousOn (fun u => (L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol false i).2.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol false l).2.fst)
  have hXc : ContinuousOn (fun u => (Z u i).1 - (Z u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol false i).1.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol false l).1.fst)
  have hOd : Continuous (outForce χ F.E.ζ (F.E.ε N) L.I.d) :=
    miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) L.I.d hε hdpos
  have hgt_c : ContinuousOn (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul (((hOd.comp_continuousOn hXc).sub (hOd.comp_continuousOn hΔBc)).norm)
  have hgf_c : ContinuousOn (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul (((hOd.comp_continuousOn hXc).sub (hOd.comp_continuousOn hΔAc)).norm)
  have hQ0 : ∀ u : ℝ, 0 ≤ ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ :=
    fun u => inv_nonneg.2 (pow_nonneg (add_nonneg hrr.le (norm_nonneg _)) 3)
  have hQc : ContinuousOn (fun u => charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N) *
      ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) (Icc L.I.a L.I.b) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.add hΔBc.norm) 3) fun u _ => ?_)
    exact pow_ne_zero _ (ne_of_gt (add_pos_of_pos_of_nonneg hrr (norm_nonneg _)))
  have hsh : ∀ k : Fin N, ∀ u ∈ Icc L.I.a L.I.b,
      ‖(L.I.ref F.E Z false u k).1 - (F.path L.I.a Zh k u).1‖ ≤ (1 + Real.exp (max 1 Cf)) * scRf N := by
    intro k u hu
    have hsk : Z L.I.a k = ((Zh k).1 - scRf N • ξ k, (Zh k).2) := by rw [hZa]; rfl
    have hd1 : ‖((Zh k).1 - scRf N • ξ k) - (Zh k).1‖ ≤ scRf N := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR0]
      exact mul_le_of_le_one_right hR0 (hξ k)
    have h1 : ‖(Z L.I.a k).1 - (Zh k).1‖ ≤ scRf N := by
      rw [hsk]
      exact hd1
    have h2 : ‖Z L.I.a k - Zh k‖ ≤ scRf N := by
      rw [hsk, Prod.norm_def]
      apply max_le
      · exact hd1
      · simp [hR0]
    exact hte_shift_path F.E hE L.I.a u (scRf N) ha hu.1 (by linarith [hu.2, hlen, hh1])
      (le_trans hu.2 hb) (le_trans hab hb) hR0 (Z L.I.a k) (Zh k) h1 h2
  have hsd : ∀ u ∈ Icc L.I.a L.I.b,
      ‖((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
        ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ ≤ 2 * ((1 + Real.exp (max 1 Cf)) * scRf N) := by
    intro u hu
    have e : ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
        ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1) =
        ((L.I.ref F.E Z false u i).1 - (F.path L.I.a Zh i u).1) -
          ((L.I.ref F.E Z false u l).1 - (F.path L.I.a Zh l u).1) := by abel
    rw [e]
    have := norm_sub_le ((L.I.ref F.E Z false u i).1 - (F.path L.I.a Zh i u).1)
      ((L.I.ref F.E Z false u l).1 - (F.path L.I.a Zh l u).1)
    linarith [hsh i u hu, hsh l u hu]
  have hKR4 : 4 * (1 + Real.exp (max 1 Cf)) * scRf N ≤ K * scRf N := mul_le_mul_of_nonneg_right hK4 hR0
  have hsmall : ∀ u ∈ Icc L.I.a L.I.b, ‖((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
        ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ ≤ rr L / 2 := fun u hu => by
    linarith [hsd u hu]
  have hcmpS : ∀ u ∈ Icc L.I.a L.I.b,
      max (rr L) ‖(F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1‖ / 2 ≤
        max (rr L) ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ ∧
      max (rr L) ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ / 2 ≤
        max (rr L) ‖(F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1‖ := fun u hu =>
    hte_shift_cmp _ _ (rr L) hrr (hsmall u hu)
  have hsec2 : ∀ u ∈ Icc L.I.a L.I.b,
      ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ ≤
      9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) *
        ((max (rr L) ‖(F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1‖) ^ 3)⁻¹ := fun u hu =>
    hte_secG (outForce χ F.E.ζ (F.E.ε N) (rr L)) (rr L) C _ hrr hC.le
      (fun x y => hsec0 F.E.ζ hE.cut (F.E.ε N) (rr L) hε hrr hεr x y) _ _ (hsd u hu) (hcmpS u hu).1
  have hpt : ∀ u ∈ Icc L.I.a L.I.b,
      charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ ≤
      (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (charge N *
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ +
          charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
      charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N) *
        ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ := by
    intro u hu
    have hAn : dPlus L.I.h N ≤ ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ := hann false u hu
    have hBn : dPlus L.I.h N ≤ ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ := hann true u hu
    have hAr : rr L ≤ ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ := by linarith
    have hBr : rr L ≤ ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ := by linarith
    have hA0 : 0 < ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ := lt_of_lt_of_le hrr hAr
    -- the two outer forces coincide with the Coulomb kernel on the reference differences
    have e1 : outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) =
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) := by
      rw [hfarR _ (by linarith), hfarD _ (by linarith)]
    have e2 : outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) =
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) := by
      rw [hfarR _ (by linarith), hfarD _ (by linarith)]
    have htri : ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ ≤
        ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ +
        ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)‖ := by
      have e : outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1) =
          (outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
            outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)) +
          (outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
            outForce χ F.E.ζ (F.E.ε N) (rr L) ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1)) := by abel
      rw [e]
      exact norm_add_le _ _
    have hBA : ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ ≤
        ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ := by
      rw [e1, e2]
      have e : outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) -
          outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) =
          (outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)) -
          (outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)) := by abel
      rw [e]
      have := norm_sub_le (outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1))
            (outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1))
      linarith
    set dA := (L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1 with hdA
    set dB := (L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1 with hdB
    set dH := (F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1 with hdH
    set dX := (Z u i).1 - (Z u l).1 with hdX
    have hAn' : dPlus L.I.h N ≤ ‖dA‖ := hAn
    have hBn' : dPlus L.I.h N ≤ ‖dB‖ := hBn
    have hA_ne : dA ≠ 0 := norm_pos_iff.mp hA0
    have hB_ne : dB ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrr hBr)
    have hsecT := hsec2 u hu
    have hPH : ‖dA‖ / 2 ≤ max (rr L) ‖dH‖ := by
      have h1 := (hcmpS u hu).2
      rw [max_eq_right hAr] at h1
      linarith
    have hgf_le : ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dA - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ ≤
        ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖ := by
      have e : outForce χ F.E.ζ (F.E.ε N) L.I.d dA - outForce χ F.E.ζ (F.E.ε N) L.I.d dB =
          (outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB) -
            (outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA) := by abel
      rw [e]
      exact norm_sub_le _ _
    have hsum_gt : 0 ≤ ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hQ0' : 0 ≤ ((rr L + ‖dB‖) ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (add_nonneg hrr.le (norm_nonneg _)) 3)
    have hR0c : 0 ≤ 864 * C * (1 + Real.exp (max 1 Cf)) * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hCs.le) hsum_gt
    have hQnn : 0 ≤ 9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖dB‖) ^ 3)⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hCs.le) hR0) hQ0'
    have hT2 : ‖outForce χ F.E.ζ (F.E.ε N) (rr L) dA - outForce χ F.E.ζ (F.E.ε N) (rr L) dH‖ ≤
        864 * C * (1 + Real.exp (max 1 Cf)) * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖) +
        9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖dB‖) ^ 3)⁻¹ := by
      by_cases hcase : ‖dA - dB‖ ≤ ‖dA‖ / 2
      · -- the denominators of the two references are comparable
        have hBle : ‖dB‖ ≤ 2 * ‖dA‖ := by
          have h1 := norm_sub_norm_le dB dA
          rw [norm_sub_rev dB dA] at h1
          linarith
        have hQpos : 0 < rr L + ‖dB‖ := add_pos_of_pos_of_nonneg hrr (norm_nonneg _)
        have hQPH : (rr L + ‖dB‖) / 8 ≤ max (rr L) ‖dH‖ := by
          have h2 : rr L + ‖dB‖ ≤ 2 * ‖dB‖ := by linarith
          linarith
        have hInv : (max (rr L) ‖dH‖ ^ 3)⁻¹ ≤ 512 * ((rr L + ‖dB‖) ^ 3)⁻¹ := by
          have h3 := pow_le_pow_left₀ (div_pos hQpos (by norm_num)).le hQPH 3
          have h4 : (512 : ℝ) * ((rr L + ‖dB‖) ^ 3)⁻¹ = (((rr L + ‖dB‖) / 8) ^ 3)⁻¹ := by
            rw [div_pow, inv_div]
            ring
          rw [h4]
          exact inv_anti₀ (pow_pos (div_pos hQpos (by norm_num)) 3) h3
        have hnn : 0 ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) :=
          mul_nonneg (mul_nonneg (by norm_num) hC.le) (mul_nonneg (by norm_num) (mul_nonneg hCs.le hR0))
        calc _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * ((max (rr L) ‖dH‖) ^ 3)⁻¹ := hsecT
          _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (512 * ((rr L + ‖dB‖) ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left hInv hnn
          _ = 9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖dB‖) ^ 3)⁻¹ := by ring
          _ ≤ _ := by linarith
      · push_neg at hcase
        have hcoul := hte_coulomb_inj dA dB hA_ne hB_ne (1 / 2) (by norm_num) (by norm_num)
          (by linarith)
        rw [← hfarD dA hAn', ← hfarD dB hBn'] at hcoul
        have hfin : (‖dA‖ ^ 2)⁻¹ ≤ 6 * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
            ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖) := by
          linarith [hgf_le]
        have hInv8 : (max (rr L) ‖dH‖ ^ 3)⁻¹ ≤ 8 * (‖dA‖ ^ 3)⁻¹ := by
          have h3 := pow_le_pow_left₀ (div_pos (norm_pos_iff.mpr hA_ne) (by norm_num)).le hPH 3
          have h4 : (8 : ℝ) * (‖dA‖ ^ 3)⁻¹ = ((‖dA‖ / 2) ^ 3)⁻¹ := by
            rw [div_pow, inv_div]
            ring
          rw [h4]
          exact inv_anti₀ (pow_pos (div_pos (norm_pos_iff.mpr hA_ne) (by norm_num)) 3) h3
        have hid : ‖dA‖ * (‖dA‖ ^ 3)⁻¹ = (‖dA‖ ^ 2)⁻¹ := by
          field_simp
        have hRA : scRf N * (‖dA‖ ^ 3)⁻¹ ≤ (‖dA‖ ^ 2)⁻¹ := by
          rw [← hid]
          have hRle : scRf N ≤ ‖dA‖ := le_trans hR_le hAr
          exact mul_le_mul_of_nonneg_right hRle (inv_nonneg.2 (pow_nonneg (norm_nonneg _) 3))
        have hnn : 0 ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) :=
          mul_nonneg (mul_nonneg (by norm_num) hC.le) (mul_nonneg (by norm_num) (mul_nonneg hCs.le hR0))
        have hCC' : 0 ≤ 144 * C * (1 + Real.exp (max 1 Cf)) := mul_nonneg (mul_nonneg (by norm_num) hC.le) hCs.le
        calc _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * ((max (rr L) ‖dH‖) ^ 3)⁻¹ := hsecT
          _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (8 * (‖dA‖ ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left hInv8 hnn
          _ = 144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * (‖dA‖ ^ 3)⁻¹) := by ring
          _ ≤ 144 * C * (1 + Real.exp (max 1 Cf)) * (‖dA‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hRA hCC'
          _ ≤ 144 * C * (1 + Real.exp (max 1 Cf)) * (6 * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
            ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖)) :=
              mul_le_mul_of_nonneg_left hfin hCC'
          _ ≤ _ := by nlinarith
    have hsum : ‖outForce χ F.E.ζ (F.E.ε N) (rr L) dB - outForce χ F.E.ζ (F.E.ε N) (rr L) dH‖ ≤
        (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖) +
        9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖dB‖) ^ 3)⁻¹ := by
      linarith [htri, hBA, hT2]
    calc charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) dB - outForce χ F.E.ζ (F.E.ε N) (rr L) dH‖
        ≤ charge N * ((1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dB‖ +
          ‖outForce χ F.E.ζ (F.E.ε N) L.I.d dX - outForce χ F.E.ζ (F.E.ε N) L.I.d dA‖) +
          9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖dB‖) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hsum (hte_charge_nonneg N)
      _ = _ := by ring
  have hgt_nn : ∀ u : ℝ, 0 ≤ charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ :=
    fun u => mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)
  have hgf_nn : ∀ u : ℝ, 0 ≤ charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ :=
    fun u => mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)
  have hGc : ContinuousOn (fun u => (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ +
      charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
      charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N) *
        ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) (Icc L.I.a L.I.b) :=
    (continuousOn_const.mul (hgt_c.add hgf_c)).add hQc
  have hmono := hte_int_mono hab hGc (fun u _ => mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)) hpt
  have hI_t : IntervalIntegrable (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) volume L.I.a L.I.b :=
    hgt_c.intervalIntegrable_of_Icc hab
  have hI_f : IntervalIntegrable (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) volume L.I.a L.I.b :=
    hgf_c.intervalIntegrable_of_Icc hab
  have hI_Q : IntervalIntegrable (fun u => charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N) *
      ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) volume L.I.a L.I.b :=
    hQc.intervalIntegrable_of_Icc hab
  have hI_A : IntervalIntegrable (fun u => (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ +
      charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖)) volume L.I.a L.I.b :=
    (continuousOn_const.mul (hgt_c.add hgf_c)).intervalIntegrable_of_Icc hab
  have hGint : (∫ u in L.I.a..L.I.b, (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * (charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ +
      charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
      charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N) *
        ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) =
      (1 + 864 * C * (1 + Real.exp (max 1 Cf))) * ((∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
        ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
      (charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N)) * ∫ u in L.I.a..L.I.b, ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ := by
    rw [intervalIntegral.integral_add hI_A hI_Q, intervalIntegral.integral_const_mul (1 + 864 * C * (1 + Real.exp (max 1 Cf))),
      intervalIntegral.integral_add hI_t hI_f,
      intervalIntegral.integral_const_mul (charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N))]
  have hJ0 : 0 ≤ (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
      ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖ :=
    add_nonneg (intervalIntegral.integral_nonneg hab fun u _ => hgt_nn u)
      (intervalIntegral.integral_nonneg hab fun u _ => hgf_nn u)
  have hJQ : 0 ≤ ∫ u in L.I.a..L.I.b, ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ :=
    intervalIntegral.integral_nonneg hab fun u _ => hQ0 u
  have hRJ : 0 ≤ scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ :=
    mul_nonneg (mul_nonneg hR0 (hte_charge_nonneg N)) hJQ
  have hfin1 := mul_le_mul_of_nonneg_right hK1 hJ0
  have hfin2 := mul_le_mul_of_nonneg_right hK9 hRJ
  calc _ ≤ _ := hmono
    _ = _ := hGint
    _ ≤ K * ((∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖) +
            (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
              outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1)‖) +
            scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) := by
      nlinarith [hfin1, hfin2]
