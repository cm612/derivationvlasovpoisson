module

public import ChaosF.Section7.Proofs.HatErrE8
public import ChaosF.Section7.Proofs.HatErrE2
public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section7.Proofs.HatErrD4
public import ChaosF.Section4.Proofs.PointwisePairCosts
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.SquareExteriorSecant

/-! # hat_error piece (E3): the jimp level bound for back = false

Side hypotheses added (they hold in the situation of `hte_hat`): `InTime`, `0 < h`, `h ≤ 1`, `0 < ε`, `ε ≤ rr/16`,
`0 < rr`, and `K scRf N ≤ rr` (the shift radius is small compared with `r`; `K` is the constant of the conclusion).
No `S₀`-restriction is needed: the sum defining `jimp` runs over all `l ≠ i`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

set_option maxHeartbeats 800000 in
/-- (E3) back = false: moving the marks at `a` by the shift changes `J^a` by `C (Drow + h R)`. -/
theorem hte_E3 (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → L.I.InTime F.E.T → 0 < L.I.h → L.I.h ≤ 1 → 0 < F.E.ε N → F.E.ε N ≤ rr L / 16 →
      0 < rr L → K * scRf N ≤ rr L → ∀ i ∈ S,
      ‖jimp F L χ (L.I.from' false) (Z (L.I.from' false)) i - jimp F L χ L.I.a Zh i‖ ≤
        K * (Drow F L false (Z (L.I.from' false)) i + L.I.h * scRf N) := by
  obtain ⟨C, hC, hsec0⟩ := square_exterior_secant χ hχ
  have hCs : 0 < 1 + Real.exp (max 1 Cf) := by linarith [Real.exp_pos (max 1 Cf)]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 144 * C * (1 + Real.exp (max 1 Cf)) + |Cf| * (1 + Real.exp (max 1 Cf)) +
      4 * (1 + Real.exp (max 1 Cf)) + 1 := ⟨_, rfl⟩
  have hCC : 0 ≤ C * (1 + Real.exp (max 1 Cf)) := mul_nonneg hC.le hCs.le
  have hKpos : 0 < K := by rw [hKdef]; nlinarith [abs_nonneg Cf]
  have hK144 : 144 * C * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith [abs_nonneg Cf]
  have hK4 : 4 * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith [abs_nonneg Cf]
  have hKf : |Cf| * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; nlinarith [abs_nonneg Cf]
  refine ⟨K, hKpos, 0, ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hF hLo hPD hξ hZa hU hI hh hh1 hε hεr hrr hKR i hi
  have hE : F.E.Good pad Cf cf := (hF false).env
  have hsol : F.E.Solution Z := hPD.sol
  have hlen : L.I.b - L.I.a ≤ L.I.h := hPD.ok.len
  have hab := hI.order
  have ha := hI.start
  have hb := hI.stop
  have hCf : 0 < Cf := hE.data.C_pos
  have hR0 : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hfa : L.I.from' false = L.I.a := by simp [Step.from']
  have hKR' : 4 * (1 + Real.exp (max 1 Cf)) * scRf N ≤ rr L :=
    le_trans (mul_le_mul_of_nonneg_right hK4 hR0) hKR
  have hp := hE.data.pad_pos
  have hwin : ∀ u ∈ Icc L.I.a L.I.b, u ∈ paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hw0 : L.I.a ∈ Icc L.I.a L.I.b := ⟨le_rfl, hab⟩
  -- continuity of the flow from `a` with a fixed phase
  have hφc : ∀ z : Phase, ContinuousOn (fun u => F.E.φ u L.I.a z) (Icc L.I.a L.I.b) := fun z =>
    hE.flow.joint_continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      (fun t ht => ⟨hwin t ht, hwin L.I.a hw0, mem_univ _⟩)
  have hΔZ : ∀ k : Fin N, ContinuousOn (fun u => (F.path L.I.a (Z L.I.a) k u).1) (Icc L.I.a L.I.b) :=
    fun k => (pointwise_mark_cont hE L.I hI Z hsol false k).2.fst
  have hΔH : ∀ k : Fin N, ContinuousOn (fun u => (F.path L.I.a Zh k u).1) (Icc L.I.a L.I.b) :=
    fun k => (hφc (Zh k)).fst
  have hOZ : ∀ l : Fin N, ContinuousOn
      (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1) (Icc L.I.a L.I.b) :=
    fun l => (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn ((hΔZ i).sub (hΔZ l))
  have hOH : ∀ l : Fin N, ContinuousOn
      (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1) (Icc L.I.a L.I.b) :=
    fun l => (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn ((hΔH i).sub (hΔH l))
  have hfZ := pointwise_field_cont hE L.I hI false Z i
  have hfH := pointwise_field_cont hE L.I hI false (fun _ => Zh) i
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fin N → ℝ → ℝ, ∀ l u, Q l u = ((rr L + ‖(F.rel L.I.a (Z L.I.a) i l u).1‖) ^ 3)⁻¹ :=
    ⟨fun l u => ((rr L + ‖(F.rel L.I.a (Z L.I.a) i l u).1‖) ^ 3)⁻¹, fun _ _ => rfl⟩
  have hQc : ∀ l : Fin N, ContinuousOn (fun u => Q l u) (Icc L.I.a L.I.b) := fun l =>
    ContinuousOn.congr (ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.add ((hΔZ i).sub (hΔZ l)).norm) 3)
      fun u _ => pow_ne_zero _ (ne_of_gt (add_pos_of_pos_of_nonneg hrr (norm_nonneg _))))
      (fun u _ => hQdef l u)
  -- shifts of the marks
  have hk_all : ∀ k : Fin N, ‖(Z L.I.a k).1 - (Zh k).1‖ ≤ scRf N ∧ ‖Z L.I.a k - Zh k‖ ≤ scRf N := by
    intro k
    have hsk : Z L.I.a k = ((Zh k).1 - scRf N • ξ k, (Zh k).2) := by rw [hZa]; rfl
    have hd1 : ‖((Zh k).1 - scRf N • ξ k) - (Zh k).1‖ ≤ scRf N := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR0]
      exact mul_le_of_le_one_right hR0 (hξ k)
    refine ⟨?_, ?_⟩
    · rw [hsk]; exact hd1
    · rw [hsk, Prod.norm_def]
      apply max_le
      · exact hd1
      · simp [hR0]
  have hsh_k : ∀ k : Fin N, ∀ u ∈ Icc L.I.a L.I.b,
      ‖(F.path L.I.a (Z L.I.a) k u).1 - (F.path L.I.a Zh k u).1‖ ≤ (1 + Real.exp (max 1 Cf)) * scRf N :=
    fun k u hu => hte_shift_path F.E hE L.I.a u (scRf N) ha hu.1 (by linarith [hu.2, hlen, hh1])
      (le_trans hu.2 hb) (le_trans hab hb) hR0 (Z L.I.a k) (Zh k) (hk_all k).1 (hk_all k).2
  -- the pair terms: the difference of the two relative positions
  -- pointwise bounds
  have hmaxQ : ∀ t : ℝ, 0 ≤ t → (max (rr L) t ^ 3)⁻¹ ≤ 8 * ((rr L + t) ^ 3)⁻¹ := by
    intro t ht
    have h1 : (rr L + t) / 2 ≤ max (rr L) t := by linarith [le_max_left (rr L) t, le_max_right (rr L) t]
    have hpos : 0 < (rr L + t) / 2 := by linarith
    have h3 := pow_le_pow_left₀ hpos.le h1 3
    have h4 : (8 : ℝ) * ((rr L + t) ^ 3)⁻¹ = (((rr L + t) / 2) ^ 3)⁻¹ := by
      rw [div_pow, inv_div]; ring
    rw [h4]
    exact inv_anti₀ (pow_pos hpos 3) h3
  have hl_bound : ∀ (l : Fin N) (u : ℝ), u ∈ Icc L.I.a L.I.b →
      ‖outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖ ≤
        144 * C * (1 + Real.exp (max 1 Cf)) * scRf N * Q l u := by
    intro l u hu
    have hA : ‖(F.path L.I.a Zh i u).1 - (F.path L.I.a (Z L.I.a) i u).1‖ ≤ (1 + Real.exp (max 1 Cf)) * scRf N := by
      rw [norm_sub_rev]; exact hsh_k i u hu
    have hB : ‖(F.path L.I.a Zh l u).1 - (F.path L.I.a (Z L.I.a) l u).1‖ ≤ (1 + Real.exp (max 1 Cf)) * scRf N := by
      rw [norm_sub_rev]; exact hsh_k l u hu
    have hδ : ‖(F.rel L.I.a Zh i l u).1 - (F.rel L.I.a (Z L.I.a) i l u).1‖ ≤
        2 * ((1 + Real.exp (max 1 Cf)) * scRf N) := by
      show ‖((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1) -
        ((F.path L.I.a (Z L.I.a) i u).1 - (F.path L.I.a (Z L.I.a) l u).1)‖ ≤ _
      have e : ((F.path L.I.a Zh i u).1 - (F.path L.I.a Zh l u).1) -
          ((F.path L.I.a (Z L.I.a) i u).1 - (F.path L.I.a (Z L.I.a) l u).1) =
          ((F.path L.I.a Zh i u).1 - (F.path L.I.a (Z L.I.a) i u).1) -
            ((F.path L.I.a Zh l u).1 - (F.path L.I.a (Z L.I.a) l u).1) := by abel
      rw [e]
      have := norm_sub_le ((F.path L.I.a Zh i u).1 - (F.path L.I.a (Z L.I.a) i u).1)
        ((F.path L.I.a Zh l u).1 - (F.path L.I.a (Z L.I.a) l u).1)
      linarith
    have hdle : ‖(F.rel L.I.a (Z L.I.a) i l u).1 - (F.rel L.I.a Zh i l u).1‖ ≤ rr L / 2 := by
      rw [norm_sub_rev]; linarith
    have hsecl := hte_secG (outForce χ F.E.ζ (F.E.ε N) (rr L)) (rr L) C (2 * ((1 + Real.exp (max 1 Cf)) * scRf N))
      hrr hC.le (fun x y => hsec0 F.E.ζ hE.cut (F.E.ε N) (rr L) hε hrr hεr x y) _ _ hδ
      (hte_shift_cmp _ _ (rr L) hrr hdle).2
    have hnn : 0 ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) (mul_nonneg (by norm_num) (mul_nonneg hCs.le hR0))
    rw [norm_sub_rev, hQdef]
    calc _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) *
          ((max (rr L) ‖(F.rel L.I.a (Z L.I.a) i l u).1‖ ^ 3)⁻¹) := hsecl
      _ ≤ 9 * C * (2 * ((1 + Real.exp (max 1 Cf)) * scRf N)) *
          (8 * ((rr L + ‖(F.rel L.I.a (Z L.I.a) i l u).1‖) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hmaxQ _ (norm_nonneg _)) hnn
      _ = 144 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ((rr L + ‖(F.rel L.I.a (Z L.I.a) i l u).1‖) ^ 3)⁻¹ := by
          ring
  have hEbound : ∀ u ∈ Icc L.I.a L.I.b,
      ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zh i u).1‖ ≤
        Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) := by
    intro u hu
    have hl := dns_E_lip hE.data (hwin u hu) (F.path L.I.a (Z L.I.a) i u).1 (F.path L.I.a Zh i u).1
    exact le_trans hl (mul_le_mul_of_nonneg_left (hsh_k i u hu) hCf.le)
  have hpt : ∀ u ∈ Icc L.I.a L.I.b,
      ‖(charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
          ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) -
        (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1)‖ ≤
      144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) +
        Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) := by
    intro u hu
    have hX : ‖(∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1) -
        ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1‖ ≤
        144 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ∑ l ∈ Finset.univ.erase i, Q l u := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hl_bound l u hu)
    have hE' := hEbound u hu
    have e : (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
          ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) -
        (charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1) =
        charge N • ((∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1) -
          ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1) -
        (ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 - ChaosF.E F.E.f u (F.path L.I.a Zh i u).1) := by
      rw [smul_sub]; abel
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul, Real.norm_of_nonneg (hte_charge_nonneg N)]
    have h1 := mul_le_mul_of_nonneg_left hX (hte_charge_nonneg N)
    have e2 : charge N * (144 * C * (1 + Real.exp (max 1 Cf)) * scRf N * ∑ l ∈ Finset.univ.erase i, Q l u) =
        144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) := by ring
    linarith [h1, hE', e2]
  -- continuity
  have hDZc : ContinuousOn (fun u => charge N • ∑ l ∈ Finset.univ.erase i,
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1) (Icc L.I.a L.I.b) :=
    ((continuousOn_const (c := charge N)).smul (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hOZ l)).sub hfZ
  have hDHc : ContinuousOn (fun u => charge N • ∑ l ∈ Finset.univ.erase i,
      outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a Zh i u).1) (Icc L.I.a L.I.b) :=
    ((continuousOn_const (c := charge N)).smul (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hOH l)).sub hfH
  have hPc : ContinuousOn (fun u => scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul (continuousOn_finsetSum (Finset.univ.erase i) fun l _ => hQc l)
  have hGc : ContinuousOn (fun u => 144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) +
      Cf * ((1 + Real.exp (max 1 Cf)) * scRf N)) (Icc L.I.a L.I.b) :=
    (continuousOn_const.mul hPc).add continuousOn_const
  -- the integral of the bound
  have hIP : ∫ u in L.I.a..L.I.b, scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u =
      scRf N * charge N * ∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, Q l u := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun l _ =>
      (hQc l).intervalIntegrable_of_Icc hab]
  have hIG : ∫ u in L.I.a..L.I.b, (144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) +
      Cf * ((1 + Real.exp (max 1 Cf)) * scRf N)) =
      144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, Q l u) +
        (L.I.b - L.I.a) * (Cf * ((1 + Real.exp (max 1 Cf)) * scRf N)) := by
    rw [intervalIntegral.integral_add ((hPc.intervalIntegrable_of_Icc hab).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hIP, intervalIntegral.integral_const, smul_eq_mul]
  have hDrow : Drow F L false (Z L.I.a) i =
      scRf N * charge N * ∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, Q l u := by
    unfold Drow
    simp only [hQdef, hfa]
  have hD0 : 0 ≤ scRf N * charge N * ∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, Q l u :=
    mul_nonneg (mul_nonneg hR0 (hte_charge_nonneg N)) (Finset.sum_nonneg fun l _ =>
      intervalIntegral.integral_nonneg hab fun u _ => by
        rw [hQdef]; exact inv_nonneg.2 (pow_nonneg (add_nonneg hrr.le (norm_nonneg _)) 3))
  have hR1 : Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) ≤ K * scRf N := by
    have h1 : Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) ≤ |Cf| * ((1 + Real.exp (max 1 Cf)) * scRf N) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cf) (mul_nonneg hCs.le hR0)
    have h2 : |Cf| * ((1 + Real.exp (max 1 Cf)) * scRf N) ≤ K * scRf N := by
      have := mul_le_mul_of_nonneg_right hKf hR0
      linarith
    linarith
  have hfield : (L.I.b - L.I.a) * (Cf * ((1 + Real.exp (max 1 Cf)) * scRf N)) ≤ L.I.h * (K * scRf N) :=
    mul_le_mul hlen hR1 (mul_nonneg hCf.le (mul_nonneg hCs.le hR0)) hh.le
  -- assembly
  rw [hfa]
  have hJ := hte_jimp_diff hab hh hlen
    (fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a (Z L.I.a) i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1)
    (fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Zh i l u).1 -
        ChaosF.E F.E.f u (F.path L.I.a Zh i u).1)
    (fun u => 144 * C * (1 + Real.exp (max 1 Cf)) * (scRf N * charge N * ∑ l ∈ Finset.univ.erase i, Q l u) +
        Cf * ((1 + Real.exp (max 1 Cf)) * scRf N))
    hDZc hDHc hGc hpt
  refine le_trans (le_of_eq ?_) (le_trans hJ ?_)
  · rfl
  · rw [hIG, hDrow]
    have hm := mul_le_mul_of_nonneg_right hK144 hD0
    linarith [hm, hfield]

end S7

end ChaosF
