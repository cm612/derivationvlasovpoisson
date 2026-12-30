module

public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Gen.EnvVel

/-! # The work integrand and the exact weights used in the dyadic sum -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
  (i j : Fin N)

noncomputable def pth_work_speed (back : Bool) : ℝ :=
  spd F L back (Z (L.I.from' back)) i j

noncomputable def pth_work_fn (back : Bool) (t : ℝ) : ℝ :=
  charge N * inner ℝ (fineK F.E F.Kt N (yv F L Z U back i j t))
    (F.coef (L.I.from' back) (Z (L.I.from' back)) i j t)

theorem pth_work_pair (back : Bool) : pairWork F L Z U back i j =
    ∫ t in Icc L.I.b L.T', pth_work_fn F L Z U i j back t := by
  unfold pth_work_fn pairWork Pred.workAt
  rw [integral_const_mul]

theorem pth_work_fn_int (back : Bool) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hsetup : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    (hε : 0 < F.E.ε N) (hy : ContinuousOn (yv F L Z U back i j) (Icc L.I.b L.T')) :
    IntegrableOn (pth_work_fn F L Z U i j back) (Icc L.I.b L.T') := by
  let s := L.I.from' back
  have hd := hsetup.env.data
  have hs : s ∈ Icc 0 F.E.T := ⟨hsetup.ok.start.trans hsetup.mem.1,hsetup.mem.2.trans hsetup.ok.stop⟩
  have hwin (u : ℝ) (hu : u ∈ Icc 0 F.E.T) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hu.1,hd.pad_pos],by linarith [hu.2,hd.pad_pos]⟩
  have hpath (i : Fin N) := pi_path_cont s (Z s) pad Cf cf hsetup.env hs hs.1 hsetup.ok.stop i
  have hscore (i : Fin N) : ContinuousOn (fun t => F.E.s t (F.path s (Z s) i t)) (Icc s F.θ) :=
    (hsetup.env.vel.cont).comp (continuousOn_id.prodMk (hpath i))
      (fun t ht => ⟨hwin _ ⟨hs.1.trans ht.1,ht.2.trans hsetup.ok.stop⟩,mem_univ _⟩)
  have hcoef : ContinuousOn (F.coef s (Z s) i j) (Icc s F.θ) := by
    rw [F.coef_fun_eq_vel]
    exact (show ContinuousOn (fun _ : ℝ => F.P.ω (‖(F.rel s (Z s) i j F.α).2‖ / scBf N)) (Icc s F.θ) from continuousOn_const).smul ((hscore i).sub (hscore j))
  have hK : Continuous (fineK F.E F.Kt N) := (pi_core_continuous hsetup.env.cut hε).sub hsetup.ok.smoothed.smooth.continuous
  have hs' : s ≤ L.I.b := by cases back <;> simp [s,Step.from',hok.order]
  exact ((show ContinuousOn (fun _ : ℝ => charge N) (Icc L.I.b L.T') from continuousOn_const).mul
    ((hK.comp_continuousOn hy).inner (hcoef.mono (Icc_subset_Icc hs' hok.stop)))).integrableOn_Icc

noncomputable def pth_work_sup (κ z : ℝ) (back : Bool) : ℝ :=
  sSup (insert 0 ((fun t => ‖yv F L Z U false i j t - yv F L Z U true i j t‖) ''
    {t ∈ Icc L.I.b L.T' | ‖yv F L Z U back i j t‖ ≤ κ*z}))

theorem pth_work_sup_bound (κ z : ℝ) (back : Bool)
    (hy : ∀ b, ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T')) :
    0 ≤ pth_work_sup F L Z U i j κ z back ∧ ∀ t ∈ Icc L.I.b L.T',
      ‖yv F L Z U back i j t‖ ≤ κ*z →
      ‖yv F L Z U false i j t - yv F L Z U true i j t‖ ≤ pth_work_sup F L Z U i j κ z back := by
  let f := fun t => ‖yv F L Z U false i j t - yv F L Z U true i j t‖
  have hc : ContinuousOn f (Icc L.I.b L.T') := ((hy false).sub (hy true)).norm
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hb : BddAbove (insert 0 (f '' {t ∈ Icc L.I.b L.T' | ‖yv F L Z U back i j t‖ ≤ κ*z})) := by
    refine ⟨max 0 C,?_⟩
    rintro x (rfl|⟨t,ht,rfl⟩)
    · exact le_max_left _ _
    · exact (hC (mem_image_of_mem _ ht.1)).trans (le_max_right _ _)
  exact ⟨le_csSup hb (mem_insert _ _),fun t ht h =>
    le_csSup hb (mem_insert_of_mem _ (mem_image_of_mem _ ⟨ht,h⟩))⟩

noncomputable def pth_work_weight (κ z : ℝ) (back : Bool) : ℝ :=
  let Zs := Z (L.I.from' back)
  let y := yv F L Z U back
  let J := Icc L.I.b L.T'
  Ww F L back Zs y κ z J i j * pth_work_sup F L Z U i j κ z back +
    Uw F L back Zs y κ z J i j / min 1 (pth_work_speed F L Z i j back) *
      (dvv F L Z i + dvv F L Z j)

lemma pth_work_weight_nonneg (κ z : ℝ) (back : Bool) (hz : 0 < z)
    (hδ : 0 ≤ dvv F L Z i + dvv F L Z j)
    (hy : ∀ b, ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T')) :
    0 ≤ pth_work_weight F L Z U i j κ z back := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hw : 0 ≤ pth_work_speed F L Z i j back := norm_nonneg _
  have hd := (pth_work_sup_bound F L Z U i j κ z back hy).1
  unfold pth_work_weight Ww Uw
  dsimp only
  split <;> positivity

end ChaosF.Proofs
