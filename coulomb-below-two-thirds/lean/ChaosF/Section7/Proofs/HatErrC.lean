module

public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section7.Proofs.SquareInherit
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # hat_error piece (1): the flow step, `err ≤ C |e - Ĵ|` -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (1) Flow step: the error is controlled by the offset `e_i` and the distance of `J^s` to `\hat J`. -/
theorem hte_flow (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
      (S₀ S : Finset (Fin N)) (κ c c₀ Λ₀ Λ Λ₁ : ℝ) (m₁ : ℕ) (Zh : Config N) (ξ : Fin N → Pos),
      (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → ∀ i ∈ S, ∀ back,
        err F L Z U i ≤ K * (‖hteE F L Z i - jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i‖ +
          ‖jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i - Jhat F L χ Zh i‖) := by
  refine ⟨1 + Real.exp (max 1 Cf), by positivity, ?_⟩
  intro N F L Z U S₀ S κ c c₀ Λ₀ Λ Λ₁ m₁ Zh ξ hsetup hOut hdata _ hZa hU i hi back
  have hsf := hsetup false
  have hE := hsf.env
  have ht := hsf.time
  have hN1 : 1 ≤ N := Fin.pos i
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN1
  unfold Restart.Outer at hOut
  obtain ⟨hOh, -, hOℓ, -⟩ := hOut
  have hh : 0 < L.I.h := by rw [hOh, sch1]; exact powScale_pos _ (by omega)
  have hℓ : 0 < L.ℓ := by rw [hOℓ, scTau]; exact powScale_pos _ (by omega)
  have hhle : L.I.h ≤ L.ℓ := by
    rw [hOh, hOℓ, sch1, scTau, powScale, powScale]
    exact Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num)
  have hℓ1 : L.ℓ ≤ 1 := by
    rw [hOℓ, scTau, powScale]
    exact (Real.rpow_le_rpow_of_exponent_le hn (by unfold eta; norm_num : ((-100194:ℤ):ℝ)*eta ≤ 0)).trans_eq (Real.rpow_zero _)
  have hh1 : L.I.h ≤ 1 := hhle.trans hℓ1
  have ha : 0 ≤ L.I.a := hsf.ok.start.trans hdata.ok.start
  have hab := hdata.ok.order
  have hbT : L.I.b ≤ T := hdata.ok.suffix.trans (hdata.ok.stop.trans (by simpa [ht] using hsf.ok.stop))
  have hsufT : L.T' ≤ T := hdata.ok.stop.trans (by simpa [ht] using hsf.ok.stop)
  have hsuf := hdata.ok.suffix
  have hb0 : 0 ≤ L.I.b := ha.trans hab
  have hwin (u : ℝ) (hu : u ∈ Icc 0 T) : u ∈ paddedWindow F.E.T pad := by
    rw [ht]
    exact ⟨by linarith [hE.data.pad_pos, hu.1], by linarith [hE.data.pad_pos, hu.2]⟩
  -- the foot of the path from `a`, and its flow to `b`
  set zb := F.E.φ L.I.b L.I.a (Z L.I.a i) with hzb
  set Jh := Jhat F L χ Zh i with hJh
  set D := ‖hteE F L Z i - Jh‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have hpa (u : ℝ) (hu : u ∈ Icc L.I.b L.T') : (F.path L.I.a (Z L.I.a) i u).1 = (F.E.φ u L.I.b zb).1 := by
    have huT : u ∈ Icc 0 T := ⟨hb0.trans hu.1, hu.2.trans hsufT⟩
    have heq : F.E.φ u L.I.b zb = F.E.φ u L.I.a (Z L.I.a i) :=
      hE.flow.comp u (hwin u huT) L.I.b (hwin _ ⟨hb0, hbT⟩) L.I.a (hwin _ ⟨ha, hab.trans hbT⟩) _
    rw [heq]
    rfl
  have hUu (u : ℝ) : U i u = (F.E.φ u L.I.b (zb + (L.I.h • Jh.1, Jh.2))).1 - (F.E.φ u L.I.b zb).1 := by
    rw [hU]
    rfl
  -- the endpoint `Z b` is the perturbed flow point `zb + (h e_x, e_v)`
  have he1 : L.I.h • (hteE F L Z i).1 = (Z L.I.b i).1 - zb.1 := by
    change L.I.h • (L.I.h⁻¹ • ((Z L.I.b i).1 - (F.path L.I.a (Z L.I.a) i L.I.b).1)) = _
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rfl
  have he2 : (hteE F L Z i).2 = (Z L.I.b i).2 - zb.2 := rfl
  have hpos : ‖(Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2)) : Phase).1‖ ≤ L.I.h * D := by
    have e1 : (Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2)) : Phase).1 = L.I.h • ((hteE F L Z i).1 - Jh.1) := by
      rw [smul_sub, he1, Prod.fst_sub, Prod.fst_add]
      abel
    have hfst : ‖(hteE F L Z i).1 - Jh.1‖ ≤ D := norm_fst_le (hteE F L Z i - Jh)
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left hfst hh.le
  have hsnd : (Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2)) : Phase).2 = (hteE F L Z i).2 - Jh.2 := by
    rw [he2]
    show (Z L.I.b i).2 - (zb.2 + Jh.2) = (Z L.I.b i).2 - zb.2 - Jh.2
    abel
  have hvel : ‖(Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2)) : Phase).2‖ ≤ D := by
    rw [hsnd]
    exact norm_snd_le (hteE F L Z i - Jh)
  have hphase : ‖Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2))‖ ≤ D := by
    rw [Prod.norm_def]
    exact max_le (hpos.trans (mul_le_of_le_one_left hD0 hh1)) hvel
  have hflowb (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      ‖(F.E.φ u L.I.b (Z L.I.b i)).1 - (F.E.φ u L.I.b (zb + (L.I.h • Jh.1, Jh.2))).1‖ ≤ L.ℓ * ((1 + Real.exp (max 1 Cf)) * D) := by
    have huT : u ∈ Icc 0 T := ⟨hb0.trans hu.1, hu.2.trans hsufT⟩
    have hdiff : |u - L.I.b| ≤ L.ℓ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, hdata.ok.suffix_len, hab]
    have hprop := reference_position_propagation T pad Cf cf F.E hE ht L.I.b u ⟨hb0, hbT⟩ huT (Z L.I.b i) (zb + (L.I.h • Jh.1, Jh.2))
    have hK : 0 ≤ max 1 Cf := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
    have hexp : Real.exp (max 1 Cf * |u - L.I.b|) ≤ Real.exp (max 1 Cf) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (hdiff.trans hℓ1))
    calc _ ≤ ‖(Z L.I.b i).1 - (zb + (L.I.h • Jh.1, Jh.2)).1‖ + ‖Z L.I.b i - (zb + (L.I.h • Jh.1, Jh.2))‖ *
          Real.exp (max 1 Cf * |u - L.I.b|) * |u - L.I.b| := hprop
      _ ≤ L.ℓ * D + D * Real.exp (max 1 Cf) * L.ℓ :=
          add_le_add (hpos.trans (mul_le_mul_of_nonneg_right hhle hD0))
            (mul_le_mul (mul_le_mul hphase hexp (by positivity) hD0) hdiff (abs_nonneg _)
              (mul_nonneg hD0 (Real.exp_pos _).le))
      _ = L.ℓ * ((1 + Real.exp (max 1 Cf)) * D) := by ring
  have hsSup : sSup ((fun u => ‖(F.path L.I.b (Z L.I.b) i u).1 - ((F.path L.I.a (Z L.I.a) i u).1 + U i u)‖) '' Icc L.I.b L.T')
      ≤ L.ℓ * ((1 + Real.exp (max 1 Cf)) * D) := by
    apply csSup_le
    · exact Set.image_nonempty.mpr ⟨L.I.b, le_rfl, hsuf⟩
    · rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have hkey : (F.path L.I.b (Z L.I.b) i u).1 - ((F.path L.I.a (Z L.I.a) i u).1 + U i u) =
          (F.E.φ u L.I.b (Z L.I.b i)).1 - (F.E.φ u L.I.b (zb + (L.I.h • Jh.1, Jh.2))).1 := by
        show (F.E.φ u L.I.b (Z L.I.b i)).1 - ((F.path L.I.a (Z L.I.a) i u).1 + U i u) = _
        rw [hpa u hu, hUu u]
        abel
      rw [hkey]
      exact hflowb u hu
  have hfinal : err F L Z U i ≤ (1 + Real.exp (max 1 Cf)) * D :=
    calc err F L Z U i ≤ L.ℓ⁻¹ * (L.ℓ * ((1 + Real.exp (max 1 Cf)) * D)) :=
          mul_le_mul_of_nonneg_left hsSup (inv_nonneg.2 hℓ.le)
      _ = (1 + Real.exp (max 1 Cf)) * D := by rw [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have htri := norm_sub_le_norm_sub_add_norm_sub (hteE F L Z i) (jimp F L χ (L.I.from' back) (Z (L.I.from' back)) i) Jh
  exact hfinal.trans (mul_le_mul_of_nonneg_left (by linarith [htri]) (by positivity))
