module

public import ChaosF.Section7.Proofs.PthPathDiff

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

private noncomputable def pthW (a b t : ℝ) (f : ℝ → Pos) : Pos :=
  ∫ u in a..b, (t-u) • f u

private noncomputable def pthForceRow {N : ℕ} (V : Finset (Fin N)) (f : Fin N → ℝ → Pos) (u : ℝ) : Pos :=
  charge N • ∑ k ∈ V, f k u

private theorem pth_weight_integrable {a b t : ℝ} {f : ℝ → Pos}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun u => (t-u) • f u) volume a b :=
  ((show ContinuousOn (fun u : ℝ => t-u) (Icc a b) from continuousOn_const.sub continuousOn_id).smul hf).intervalIntegrable_of_Icc hab

private theorem pth_w_add {a b t : ℝ} {f g : ℝ → Pos} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    pthW a b t (fun u => f u + g u) = pthW a b t f + pthW a b t g := by
  unfold pthW
  simp_rw [smul_add]
  exact intervalIntegral.integral_add (pth_weight_integrable hab hf) (pth_weight_integrable hab hg)

private theorem pth_w_sub {a b t : ℝ} {f g : ℝ → Pos} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    pthW a b t (fun u => f u - g u) = pthW a b t f - pthW a b t g := by
  unfold pthW
  simp_rw [smul_sub]
  exact intervalIntegral.integral_sub (pth_weight_integrable hab hf) (pth_weight_integrable hab hg)

private theorem pth_w_split {a b t : ℝ} {g : ℝ → Pos} (hab : a ≤ b) (hbt : b ≤ t)
    (hg : ContinuousOn g (Icc a t)) :
    pthW a t t g = pthW a b t g + pthW b t t g := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (pth_weight_integrable hab (hg.mono (Icc_subset_Icc le_rfl hbt)))
    (pth_weight_integrable hbt (hg.mono (Icc_subset_Icc hab le_rfl)))).symm

private theorem pth_row_cont {N : ℕ} (V : Finset (Fin N)) (f : Fin N → ℝ → Pos)
    (J : Set ℝ) (hf : ∀ k ∈ V, ContinuousOn (f k) J) :
    ContinuousOn (pthForceRow V f) J :=
  (show ContinuousOn (fun _ : ℝ => charge N) J from continuousOn_const).smul (continuousOn_finsetSum V hf)

private theorem pth_row_sub {N : ℕ} (V : Finset (Fin N)) (f g : Fin N → ℝ → Pos) :
    (fun u => pthForceRow V f u - pthForceRow V g u) = pthForceRow V (fun k u => f k u - g k u) := by
  funext u
  simp only [pthForceRow, Finset.sum_sub_distrib, smul_sub]

private theorem pth_shift_suffix_integral {F : Pred} {N : ℕ} (L : Restart N) (Za : Config N)
    (U : Fin N → ℝ → Pos) (i j : Fin N) (t : ℝ) (hbt : L.I.b ≤ t)
    (hU : ∀ k, ContinuousOn (fun u => F.KR ((F.rel L.I.a Za i k u).1 + U i u - U k u)) (Icc L.I.b t))
    (h0 : ∀ k, ContinuousOn (fun u => F.KR (F.rel L.I.a Za i k u).1) (Icc L.I.b t)) :
    shiftQ F L U Za i j t =
      pthW L.I.b t t (pthForceRow ((Finset.univ.erase i).erase j)
        (fun k u => F.KR ((F.rel L.I.a Za i k u).1 + U i u - U k u))) -
      pthW L.I.b t t (pthForceRow ((Finset.univ.erase i).erase j)
        (fun k u => F.KR (F.rel L.I.a Za i k u).1)) := by
  let V := (Finset.univ.erase i).erase j
  let f := fun k u => F.KR ((F.rel L.I.a Za i k u).1 + U i u - U k u)
  let g := fun k u => F.KR (F.rel L.I.a Za i k u).1
  change shiftQ F L U Za i j t = pthW L.I.b t t (pthForceRow V f) - pthW L.I.b t t (pthForceRow V g)
  rw [← pth_w_sub hbt (pth_row_cont V f _ fun k _ => hU k) (pth_row_cont V g _ fun k _ => h0 k), pth_row_sub]
  change charge N • (∑ k ∈ V, ∫ u in L.I.b..t, (t-u) • (f k u - g k u)) = _
  have hi (k : Fin N) (_ : k ∈ V) :
      IntervalIntegrable (fun u => (t-u) • (f k u - g k u)) volume L.I.b t :=
    pth_weight_integrable hbt ((hU k).sub (h0 k))
  rw [← intervalIntegral.integral_finsetSum hi, ← intervalIntegral.integral_smul]
  unfold pthW
  apply intervalIntegral.integral_congr
  intro u _
  change charge N • (∑ k ∈ V, (t-u) • (f k u - g k u)) =
    (t-u) • (charge N • ∑ k ∈ V, (f k u - g k u))
  rw [← Finset.smul_sum, smul_comm]

/-- The change for a single oriented predictor has a step remainder, a suffix remainder,
and the partner's direct impulse. The backward reference additionally uses the past difference. -/
theorem pth_path_orientation {F : Pred} {N : ℕ} (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hdata : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    {i j : Fin N} (_hi : i ∈ S) (_hj : j ∈ S) (hij : i ≠ j) (_hact : Active F L Z i j)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T') (back : Bool)
    (hda : F.den L.I.a (Z L.I.a) i j = 1) (hdb : F.den L.I.b (Z L.I.b) i j = 1) :
    ‖(F.pred L.I.a (Z L.I.a) i j t).1 + shiftQ F L U (Z L.I.a) i j t -
      (F.pred L.I.b (Z L.I.b) i j t).1‖ ≤
      L.ℓ * (stepRem F L Z back Finset.univ i j + sufDiff F L Z U Finset.univ i j +
        if back then pastDiff F L Z Finset.univ i j else 0) + dirImp F L Z i j t := by
  let a := L.I.a
  let b := L.I.b
  let e := L.T'
  let V := (Finset.univ.erase i).erase j
  let ka := fun k u => F.KR (F.rel a (Z a) i k u).1
  let kb := fun k u => F.KR (F.rel b (Z b) i k u).1
  let ku := fun k u => F.KR ((F.rel a (Z a) i k u).1 + U i u - U k u)
  let kp := fun k u => F.E.K N ((Z u i).1 - (Z u k).1)
  let kr := fun k u => if back then kb k u else ka k u
  let D := fun u => charge N • kp j u
  let R := fun k u => kp k u - kr k u
  let Q := fun k u => ka k u - kb k u
  let B := fun k u => ku k u - kb k u
  have ha : F.Setup a P Bs T pad Cf cf N := hsetup false
  have hb : F.Setup b P Bs T pad Cf cf N := hsetup true
  have hab : a ≤ b := hdata.ok.order
  have hbt : b ≤ t := ht.1
  have hte : t ≤ e := ht.2
  have hbe : b ≤ e := hdata.ok.suffix
  have hat : a ≤ t := hab.trans hbt
  have hℓ : t-a ≤ L.ℓ := by linarith [hdata.ok.suffix_len]
  have hℓb : t-b ≤ L.ℓ := by linarith
  have hℓ₀ : 0 ≤ L.ℓ := by linarith
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N from by have := ha.two; omega)) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hj : j ∈ (Finset.univ.erase i : Finset (Fin N)) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hφa (k : Fin N) : ContinuousOn (F.rel a (Z a) i k) (Icc F.α F.θ) := guard_rel_cont a (Z a) P Bs T pad Cf cf ha i k
  have hφb (k : Fin N) : ContinuousOn (F.rel b (Z b) i k) (Icc F.α F.θ) := guard_rel_cont b (Z b) P Bs T pad Cf cf hb i k
  have hsub (c d : ℝ) (hc : a ≤ c) (hd : d ≤ e) : Icc c d ⊆ Icc F.α F.θ :=
    Icc_subset_Icc (hdata.ok.start.trans hc) (hd.trans hdata.ok.stop)
  have hka (k : Fin N) : ContinuousOn (ka k) (Icc F.α F.θ) := ha.ok.trunc.smooth.continuous.comp_continuousOn (hφa k).fst
  have hkb (k : Fin N) : ContinuousOn (kb k) (Icc F.α F.θ) := ha.ok.trunc.smooth.continuous.comp_continuousOn (hφb k).fst
  have hku (k : Fin N) : ContinuousOn (ku k) (Icc b e) := ha.ok.trunc.smooth.continuous.comp_continuousOn
    ((((hφa k).fst.mono (hsub b e hab le_rfl)).add (hdata.vary_cont i)).sub (hdata.vary_cont k))
  have hkp (k : Fin N) (hk : k ∈ Finset.univ.erase i) : Continuous (kp k) :=
    pth_physical_force_cont F.E Z hdata.sol ha.env.cut hε i k (Finset.ne_of_mem_erase hk).symm
  have hka₁ (k : Fin N) : ContinuousOn (ka k) (Icc a b) := (hka k).mono (hsub a b le_rfl hbe)
  have hkb₁ (k : Fin N) : ContinuousOn (kb k) (Icc a b) := (hkb k).mono (hsub a b le_rfl hbe)
  have hka₂ (k : Fin N) : ContinuousOn (ka k) (Icc b t) := (hka k).mono (hsub b t hab hte)
  have hkb₂ (k : Fin N) : ContinuousOn (kb k) (Icc b t) := (hkb k).mono (hsub b t hab hte)
  have hku₂ (k : Fin N) : ContinuousOn (ku k) (Icc b t) := (hku k).mono (Icc_subset_Icc le_rfl hte)
  have hca := pth_row_cont V ka (Icc a b) (fun k _ => hka₁ k)
  have hcb := pth_row_cont V kb (Icc a b) (fun k _ => hkb₁ k)
  have hcp := pth_row_cont V kp (Icc a b) (fun k hk => (hkp k (Finset.mem_of_mem_erase hk)).continuousOn)
  have hcd : ContinuousOn D (Icc a b) := ((hkp j hj).const_smul (charge N)).continuousOn
  have hs := pth_unclipped_affine a (Z a) P Bs T pad Cf cf ha i j hda t ⟨hat, hte.trans hdata.ok.stop⟩
  have hs' := pth_unclipped_affine b (Z b) P Bs T pad Cf cf hb i j hdb t ⟨hbt, hte.trans hdata.ok.stop⟩
  have hp := pth_physical_affine L F.E Z hdata.sol ha.env.cut hε t i
  have hsep : pthForceRow (Finset.univ.erase i) kp = fun u => pthForceRow V kp u + D u := by
    funext u
    change charge N • (∑ k ∈ Finset.univ.erase i, kp k u) =
      charge N • (∑ k ∈ V, kp k u) + charge N • kp j u
    rw [← Finset.sum_erase_add _ (fun k => kp k u) hj, smul_add]
  change (Z b i).1 + (t-b) • (Z b i).2 = (Z a i).1 + (t-a) • (Z a i).2 +
    pthW a b t (pthForceRow (Finset.univ.erase i) kp) at hp
  rw [hsep, pth_w_add hab hcp hcd] at hp
  change (F.pred a (Z a) i j t).1 = (Z a i).1 + (t-a) • (Z a i).2 + pthW a t t (pthForceRow V ka) at hs
  change (F.pred b (Z b) i j t).1 = (Z b i).1 + (t-b) • (Z b i).2 + pthW b t t (pthForceRow V kb) at hs'
  rw [pth_w_split hab hbt (pth_row_cont V ka _ fun k _ => (hka k).mono (hsub a t le_rfl hte))] at hs
  have hshift := pth_shift_suffix_integral L (Z a) U i j t hbt hku₂ hka₂
  change shiftQ F L U (Z a) i j t = pthW b t t (pthForceRow V ku) - pthW b t t (pthForceRow V ka) at hshift
  have hstep : pthW a b t (pthForceRow V ka) - pthW a b t (pthForceRow V kp) =
      -pthW a b t (pthForceRow V R) + if back then pthW a b t (pthForceRow V Q) else 0 := by
    cases back
    · have hh := pth_w_sub (t := t) hab hcp hca
      rw [pth_row_sub] at hh
      change pthW a b t (pthForceRow V R) = pthW a b t (pthForceRow V kp) - pthW a b t (pthForceRow V ka) at hh
      rw [hh]
      simp
    · have hh := pth_w_sub (t := t) hab hcp hcb
      have hh' := pth_w_sub (t := t) hab hca hcb
      rw [pth_row_sub] at hh hh'
      change pthW a b t (pthForceRow V R) = pthW a b t (pthForceRow V kp) - pthW a b t (pthForceRow V kb) at hh
      change pthW a b t (pthForceRow V Q) = pthW a b t (pthForceRow V ka) - pthW a b t (pthForceRow V kb) at hh'
      rw [hh, hh']
      simp only [ite_true]
      abel
  have hsuf := pth_w_sub (t := t) hbt (pth_row_cont V ku _ fun k _ => hku₂ k)
    (pth_row_cont V kb _ fun k _ => hkb₂ k)
  rw [pth_row_sub] at hsuf
  change pthW b t t (pthForceRow V B) = pthW b t t (pthForceRow V ku) - pthW b t t (pthForceRow V kb) at hsuf
  have hfull : (F.pred a (Z a) i j t).1 + shiftQ F L U (Z a) i j t - (F.pred b (Z b) i j t).1 =
      -pthW a b t (pthForceRow V R) + pthW b t t (pthForceRow V B) +
        (if back then pthW a b t (pthForceRow V Q) else 0) - pthW a b t D := by
    rw [hs, hs', hshift, hp]
    rw [show -pthW a b t (pthForceRow V R) + pthW b t t (pthForceRow V B) +
      (if back then pthW a b t (pthForceRow V Q) else 0) =
      (-pthW a b t (pthForceRow V R) + (if back then pthW a b t (pthForceRow V Q) else 0)) +
        pthW b t t (pthForceRow V B) by abel, ← hstep, hsuf]
    abel
  have hrc (k : Fin N) (hk : k ∈ V) : ContinuousOn (R k) (Icc a b) := by
    cases back
    · exact (hkp k (Finset.mem_of_mem_erase hk)).continuousOn.sub (hka₁ k)
    · exact (hkp k (Finset.mem_of_mem_erase hk)).continuousOn.sub (hkb₁ k)
  have hR := pth_weighted_force_bound V R a b t L.ℓ hab hbt hℓ hrc
  have hQ := pth_weighted_force_bound V Q a b t L.ℓ hab hbt hℓ (fun k _ => (hka₁ k).sub (hkb₁ k))
  have hB := pth_weighted_force_bound V B b t t L.ℓ hbt le_rfl hℓb (fun k _ => (hku₂ k).sub (hkb₂ k))
  have hBi (k : Fin N) : (∫ u in b..t, ‖B k u‖) ≤ ∫ u in b..e, ‖B k u‖ :=
    intervalIntegral.integral_mono_interval le_rfl hbt hte (ae_of_all _ fun _ => norm_nonneg _)
      (((hku k).sub ((hkb k).mono (hsub b e hab le_rfl))).norm.intervalIntegrable_of_Icc hbe)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hBi k) hq) hℓ₀)
  have hD : ‖pthW a b t D‖ ≤ dirImp F L Z i j t := pth_direct_force_bound L Z hab i j t hbt
  have hR' : ‖pthW a b t (pthForceRow V R)‖ ≤ L.ℓ * stepRem F L Z back Finset.univ i j := by
    cases back <;> exact hR
  have hQ' : ‖if back then pthW a b t (pthForceRow V Q) else 0‖ ≤
      L.ℓ * (if back then pastDiff F L Z Finset.univ i j else 0) := by
    cases back
    · simp
    · exact hQ
  have hB'' : ‖pthW b t t (pthForceRow V B)‖ ≤ L.ℓ * sufDiff F L Z U Finset.univ i j := hB'
  have hneg : ‖-pthW a b t (pthForceRow V R)‖ ≤ L.ℓ * stepRem F L Z back Finset.univ i j := by
    rw [norm_neg]
    exact hR'
  rw [hfull]
  calc
    _ ≤ L.ℓ * stepRem F L Z back Finset.univ i j + L.ℓ * sufDiff F L Z U Finset.univ i j +
        L.ℓ * (if back then pastDiff F L Z Finset.univ i j else 0) + dirImp F L Z i j t :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hneg hB'')) hQ')) hD)
    _ = _ := by ring

end ChaosF.Proofs
