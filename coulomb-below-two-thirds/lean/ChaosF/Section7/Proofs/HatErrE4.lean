module

public import ChaosF.Section7.Proofs.HatErrE7
public import ChaosF.Section7.Proofs.HatErrE2
public import ChaosF.Section7.Proofs.HatErrD3
public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section4.Proofs.PointwisePairCosts
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.SquareExteriorSecant

/-! # hat_error piece (E4): the pairs `i l` with `l ∈ S₀` for back = true

Side hypotheses added (they hold in the situation of `hte_hat`): `InTime`, `0 < h`, `h ≤ 1`, `0 < ε`, `ε ≤ rr/16`,
`0 < rr`, and `K scRf N ≤ rr` (the shift radius is small compared with `r`; `K` is the constant of the conclusion). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (E4) back = true, labels `l ∈ S₀`, `l ≠ i`. (a) secant part against the coarse array `Z a`: `h² B (dvv_i + dvv_l)`;
(b) shift part `Z a` against `Zh`: `C R q ∫ (r + |x^b_{il}|)^{-3}`, the summand of `Drow(true)`. -/
theorem hte_E4 (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → L.I.InTime F.E.T → 0 < L.I.h → L.I.h ≤ 1 → 0 < F.E.ε N → F.E.ε N ≤ rr L / 16 →
      0 < rr L → K * scRf N ≤ rr L → ∀ i ∈ S, ∀ l ∈ S₀, l ≠ i →
      (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1‖ ≤
        K * (L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l))) ∧
      (∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖ ≤
        K * (scRf N * charge N * ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1‖) ^ 3)⁻¹)) := by
  obtain ⟨C, hC, hsec0⟩ := square_exterior_secant χ hχ
  obtain ⟨N₁, hN₁⟩ := hte_pow_small c₀ hc₀
  have hCs : 0 < 1 + Real.exp (max 1 Cf) := by linarith [Real.exp_pos (max 1 Cf)]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 9216 * C * (1 + Real.exp (max 1 Cf)) + 18 * C + 4 * (1 + Real.exp (max 1 Cf)) + 1 :=
    ⟨_, rfl⟩
  have hCC := mul_pos hC hCs
  have hKpos : 0 < K := by rw [hKdef]; nlinarith
  have hK9 : 9216 * C * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith
  have hK18 : 18 * C ≤ K := by rw [hKdef]; nlinarith
  have hK4 : 4 * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith
  refine ⟨K, hKpos, N₁, ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hF hLo hPD hξ hZa hU hI hh hh1 hε hεr hrr hKR i hi l hl hli
  have hE : F.E.Good pad Cf cf := (hF false).env
  have hsol : F.E.Solution Z := hPD.sol
  have hSS : S ⊆ S₀ := (hPD.tests false).sub
  have hiS₀ : i ∈ S₀ := hSS hi
  have hlen : L.I.b - L.I.a ≤ L.I.h := hPD.ok.len
  have hab := hI.order
  have ha := hI.start
  have hb := hI.stop
  have hεr' : F.E.ε N ≤ rr L := by linarith
  have hR0 : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hη : (N : ℝ) ^ (-c₀) ≤ 1 / 5 := hN₁ N hN
  have hη0 : 0 ≤ (N : ℝ) ^ (-c₀) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hrelF := hPD.list.relative false
  have hrelT := hPD.list.relative true
  have hdv := step_dvv_ge F L Z pad Cf cf hE hsol ha hab hb
  have hpos : ∀ k : Fin N, ∀ b' : Bool, ∀ u ∈ Icc L.I.a L.I.b,
      ‖(Z u k).1 - (L.I.ref F.E Z b' u k).1‖ ≤ L.I.h * dvv F L Z k := by
    intro k b' u hu
    have e : (Z u k).1 - (L.I.ref F.E Z b' u k).1 = L.I.h • (L.I.dev F.E Z b' u k).1 := by
      unfold Step.dev
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hdv k b' u hu)) hh.le
  -- the two references of a label differ by at most `2 h dvv`
  have hX : ∀ k : Fin N, ∀ u ∈ Icc L.I.a L.I.b,
      ‖(L.I.ref F.E Z false u k).1 - (L.I.ref F.E Z true u k).1‖ ≤ 2 * (L.I.h * dvv F L Z k) := by
    intro k u hu
    have e : (L.I.ref F.E Z false u k).1 - (L.I.ref F.E Z true u k).1 =
        ((Z u k).1 - (L.I.ref F.E Z true u k).1) - ((Z u k).1 - (L.I.ref F.E Z false u k).1) := by abel
    rw [e]
    have := norm_sub_le ((Z u k).1 - (L.I.ref F.E Z true u k).1) ((Z u k).1 - (L.I.ref F.E Z false u k).1)
    linarith [hpos k true u hu, hpos k false u hu]
  have hδu : ∀ u ∈ Icc L.I.a L.I.b,
      ‖((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) - ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ ≤
        2 * (L.I.h * dvv F L Z i) + 2 * (L.I.h * dvv F L Z l) := by
    intro u hu
    have e : ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) - ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) =
        ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z true u i).1) - ((L.I.ref F.E Z false u l).1 - (L.I.ref F.E Z true u l).1) := by abel
    rw [e]
    have := norm_sub_le ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z true u i).1) ((L.I.ref F.E Z false u l).1 - (L.I.ref F.E Z true u l).1)
    linarith [hX i u hu, hX l u hu]
  -- comparability of the two reference differences with the physical one
  have hcmp : ∀ u ∈ Icc L.I.a L.I.b,
      max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ / 2 ≤
        max (rr L) ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ := fun u hu =>
    (hte_cmp_rel ((Z u i).1 - (Z u l).1) _ _ (rr L) (F.E.ε N) ((N : ℝ) ^ (-c₀)) hεr' hη0 hη
      (hrelF i hiS₀ l hl hli.symm u hu) (hrelT i hiS₀ l hl hli.symm u hu)).2
  have hsecAB : ∀ u ∈ Icc L.I.a L.I.b,
      ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1)‖ ≤
      9 * C * (2 * (L.I.h * dvv F L Z i) + 2 * (L.I.h * dvv F L Z l)) *
        ((max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ := fun u hu =>
    hte_secG (outForce χ F.E.ζ (F.E.ε N) (rr L)) (rr L) C _ hrr hC.le
      (fun x y => hsec0 F.E.ζ hE.cut (F.E.ε N) (rr L) hε hrr hεr x y) _ _ (hδu u hu) (hcmp u hu)
  have hΔc : ContinuousOn (fun u => (L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol true i).2.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol true l).2.fst)
  have hBc : ContinuousOn (fun u => (max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ ^ 3)⁻¹)
      (Icc L.I.a L.I.b) := by
    refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.sup hΔc.norm) 3) fun u _ => ?_
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hrr (le_max_left _ _)))
  have hBk : L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l) =
      charge N / L.I.h * ∫ u in L.I.a..L.I.b, (max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ ^ 3)⁻¹ :=
    rfl
  have hBk2 : charge N * ∫ u in L.I.a..L.I.b, (max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ ^ 3)⁻¹ =
      L.I.h * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l) := by
    rw [hBk]
    field_simp
  have hBnn : 0 ≤ L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l) :=
    hte_Bker_nonneg F L true (rr L) _ _ hh.le hab
  have hDnn : 0 ≤ dvv F L Z i + dvv F L Z l := add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l)
  refine ⟨?_, ?_⟩
  · -- (a) the secant part
    have hP1 : ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' true) (Z (L.I.from' true)) i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1‖ ≤
        ∫ u in L.I.a..L.I.b, (charge N * (9 * C * (2 * (L.I.h * dvv F L Z i) + 2 * (L.I.h * dvv F L Z l)))) *
          ((max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ := by
      refine hte_int_mono hab (hBc.const_mul _) (fun u _ => ?_) (fun u hu => ?_)
      · exact mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)
      · have hs := hsecAB u hu
        rw [norm_sub_rev] at hs
        exact (mul_le_mul_of_nonneg_left hs (hte_charge_nonneg N)).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul (charge N * (9 * C * (2 * (L.I.h * dvv F L Z i) + 2 * (L.I.h * dvv F L Z l))))] at hP1
    have e1 : charge N * (9 * C * (2 * (L.I.h * dvv F L Z i) + 2 * (L.I.h * dvv F L Z l))) *
        ∫ u in L.I.a..L.I.b, (max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ ^ 3)⁻¹ =
        18 * C * (L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l)) := by
      linear_combination (18 * C * L.I.h * (dvv F L Z i + dvv F L Z l)) * hBk2
    have hX0 : 0 ≤ L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hDnn) hBnn
    calc _ ≤ _ := hP1
      _ = _ := e1
      _ ≤ K * (L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) * L.I.Bker F.E true (rr L) (Z (L.I.from' true) i) (Z (L.I.from' true) l)) :=
          mul_le_mul_of_nonneg_right hK18 hX0
  · -- (b) the shift part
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
    have hΔB0 : ∀ u : ℝ, 0 ≤ ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ :=
      fun u => inv_nonneg.2 (pow_nonneg (add_nonneg hrr.le (norm_nonneg _)) 3)
    have hgc : ContinuousOn (fun u => (charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N)) *
        ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) (Icc L.I.a L.I.b) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.add hΔc.norm) 3) fun u _ => ?_)
      exact pow_ne_zero _ (ne_of_gt (add_pos_of_pos_of_nonneg hrr (norm_nonneg _)))
    have hI2 : 0 ≤ ∫ u in L.I.a..L.I.b, ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ :=
      intervalIntegral.integral_nonneg hab fun u _ => hΔB0 u
    have hP2 : ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖ ≤
        ∫ u in L.I.a..L.I.b, (charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N)) *
          ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹ := by
      refine hte_int_mono hab hgc (fun u _ => mul_nonneg (hte_charge_nonneg N) (norm_nonneg _)) (fun u hu => ?_)
      have hs := hsec2 u hu
      have hA := (hcmp u hu)
      have hB := (hcmpS u hu).2
      set PB := max (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ with hPB
      set PH := max (rr L) ‖(F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1‖ with hPH
      set PA := max (rr L) ‖(L.I.ref F.E Z false u i).1 - (L.I.ref F.E Z false u l).1‖ with hPA
      set Q := rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖ with hQ
      have hPBpos : 0 < PB := lt_of_lt_of_le hrr (le_max_left _ _)
      have hPHpos : 0 < PH := lt_of_lt_of_le hrr (le_max_left _ _)
      have hQpos : 0 < Q := add_pos_of_pos_of_nonneg hrr (norm_nonneg _)
      have hPB' : PB ≤ 2 * PA := by linarith
      have hPB'' : PB ≤ 4 * PH := by linarith
      have hQ2 : Q ≤ 2 * PB := by
        have := le_max_left (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖
        have := le_max_right (rr L) ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖
        linarith
      have hInvH : (PH ^ 3)⁻¹ ≤ 64 * (PB ^ 3)⁻¹ := by
        have h3 : PB ^ 3 / 64 ≤ PH ^ 3 := by
          rw [div_le_iff₀ (by norm_num)]
          have := pow_le_pow_left₀ hPBpos.le hPB'' 3
          linarith [show (4 * PH) ^ 3 = 64 * PH ^ 3 by ring]
        have h4 : (64 : ℝ) * (PB ^ 3)⁻¹ = (PB ^ 3 / 64)⁻¹ := by rw [inv_div]; ring
        rw [h4]
        exact inv_anti₀ (div_pos (pow_pos hPBpos 3) (by norm_num)) h3
      have hInvB : (PB ^ 3)⁻¹ ≤ 8 * (Q ^ 3)⁻¹ := by
        have h3 : Q ^ 3 / 8 ≤ PB ^ 3 := by
          rw [div_le_iff₀ (by norm_num)]
          have := pow_le_pow_left₀ hQpos.le hQ2 3
          linarith [show (2 * PB) ^ 3 = 8 * PB ^ 3 by ring]
        have h4 : (8 : ℝ) * (Q ^ 3)⁻¹ = (Q ^ 3 / 8)⁻¹ := by rw [inv_div]; ring
        rw [h4]
        exact inv_anti₀ (div_pos (pow_pos hQpos 3) (by norm_num)) h3
      have hnn : 0 ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) :=
        mul_nonneg (mul_nonneg (by norm_num) hC.le) (mul_nonneg (by norm_num) (mul_nonneg hCs.le hR0))
      have hchain : 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (PH ^ 3)⁻¹ ≤
          9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * (Q ^ 3)⁻¹ := by
        calc 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (PH ^ 3)⁻¹
            ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (64 * (PB ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left hInvH hnn
          _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) * (64 * (8 * (Q ^ 3)⁻¹)) :=
              mul_le_mul_of_nonneg_left (by linarith [hInvB]) hnn
          _ = 9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N * (Q ^ 3)⁻¹ := by ring
      have hq := mul_le_mul_of_nonneg_left (hs.trans hchain) (hte_charge_nonneg N)
      exact hq.trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul (charge N * (9216 * C * (1 + Real.exp (max 1 Cf)) * scRf N))] at hP2
    calc _ ≤ _ := hP2
      _ = (9216 * C * (1 + Real.exp (max 1 Cf))) * (scRf N * charge N * ∫ u in L.I.a..L.I.b,
          ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) := by ring
      _ ≤ K * (scRf N * charge N * ∫ u in L.I.a..L.I.b,
          ((rr L + ‖(L.I.ref F.E Z true u i).1 - (L.I.ref F.E Z true u l).1‖) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_right hK9 (mul_nonneg (mul_nonneg hR0 (hte_charge_nonneg N)) hI2)
