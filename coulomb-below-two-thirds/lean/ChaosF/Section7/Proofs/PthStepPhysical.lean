module

public import ChaosF.Section7.Proofs.PthRegularFlow
public import ChaosF.Setting.Sanity

/-! # Physical and truncated kernels agree on separated step pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

lemma pth_step_dev_pos {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hsetup : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ) (hz : F.E.Solution Z)
    (back : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b) :
    ‖(Z t i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i t).1‖ ≤
      L.I.h * dvv F L Z i := by
  have hh := (pth_regular_flow_scales hN L hok.level).1
  have ha := hsetup.ok.start.trans hok.start
  have hb := hok.suffix.trans (hok.stop.trans hsetup.ok.stop)
  have hp := (norm_fst_le (L.I.dev F.E Z back t i)).trans
    (step_dvv_ge F L Z pad Cf cf hsetup.env hz ha hok.order hb i back t ht)
  change ‖L.I.h⁻¹ • ((Z t i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i t).1)‖ ≤
    dvv F L Z i at hp
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_le_iff₀ hh] at hp

lemma pth_step_cutoff {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : BetaRange β) :
    coreRadius β N ≤ scRf N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold coreRadius scRf powScale
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num [eta]
  linarith [hβ.1]

theorem pth_step_physical {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hsetup : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ) (hz : F.E.Solution Z)
    (back : Bool) (i k : Fin N) (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b)
    (hsep : 3 * scRf N < ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1‖)
    (hsmall : L.I.h * (dvv F L Z i + dvv F L Z k) ≤
      (scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1‖) / 2) :
    let x := (Z t i).1 - (Z t k).1
    let X := (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1
    ‖x - X‖ ≤ L.I.h * (dvv F L Z i + dvv F L Z k) ∧ F.E.K N x = F.KR x := by
  intro x X
  have hd : ‖x - X‖ ≤ L.I.h * (dvv F L Z i + dvv F L Z k) := by
    have hdi := pth_step_dev_pos F L Z P Bs T pad Cf cf Λ hN hsetup hok hz back i t ht
    have hdk := pth_step_dev_pos F L Z P Bs T pad Cf cf Λ hN hsetup hok hz back k t ht
    have he : x - X = ((Z t i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i t).1) -
        ((Z t k).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) k t).1) := by
      dsimp [x, X, Pred.rel]
      abel
    rw [he, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hdi hdk)
  refine ⟨hd, ?_⟩
  have hclose : ‖x - X‖ ≤ (scRf N + ‖X‖) / 2 := hd.trans hsmall
  have htri := norm_sub_le x (x - X)
  rw [sub_sub_cancel] at htri
  change 3 * scRf N < ‖X‖ at hsep
  have hx : scRf N ≤ ‖x‖ := by linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  unfold Env.K
  rw [coreForce_eq_kernel hsetup.env.cut hε ((pth_step_cutoff hN hsetup.env.beta).trans hx),
    hsetup.ok.trunc.outside x hx]

end ChaosF.Proofs
