module

public import ChaosF.Section7.Proofs.PthDirectWindow
public import ChaosF.Section7.Proofs.PthDirectProjection
public import ChaosF.Section7.Proofs.PthDirectIntegral
public import ChaosF.Section7.Proofs.PthPathDiff
public import ChaosF.Section7.Proofs.PthWorkWeight
public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # Time-weighted direct force at a visit -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

noncomputable def pth_direct_price {N : ℕ} (F : Pred) (L : Restart N)
    (b : Bool) (Z : Config N) (i j : Fin N) : ℝ :=
  let r := L.I.pr F.E b (Z i) (Z j)
  let w := spd F L b Z i j
  charge N / r ^ 2 * min L.I.h (r / w) * (L.I.h + min (scTau N) (r / w))

theorem pth_direct_force {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    (hZ : F.E.Solution Z) (i j : Fin N) (hij : i ≠ j)
    (hs : 2 * Cf * scTau N ≤ scBf N / 4)
    (hw : scBf N / 2 ≤ pth_work_speed F L Z i j b)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
    (htv : ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤
      L.I.h * pth_work_speed F L Z i j b)
    (hsplit : let s := L.I.from' b
      let r := L.I.pr F.E b (Z s i) (Z s j)
      F.E.ε N ≤ r ∧ (∀ u ∈ Icc L.I.a L.I.b, r ≤ max (F.E.ε N) ‖(F.rel s (Z s) i j u).1‖) ∧
        ∃ v ∈ Icc L.I.a L.I.b, ‖(F.rel s (Z s) i j v).1‖ ≤ r)
    (hrel : ∀ u ∈ Icc L.I.a L.I.b, let s := L.I.from' b
      ‖((Z u i).1 - (Z u j).1) - (F.rel s (Z s) i j u).1‖ ≤
      1/4 * max (F.E.ε N) ‖(F.rel s (Z s) i j u).1‖) :
    dirImp F L Z i j t ≤ 576 * pth_direct_price F L b (Z (L.I.from' b)) i j := by
  let s := L.I.from' b
  let w := pth_work_speed F L Z i j b
  let r := L.I.pr F.E b (Z s i) (Z s j)
  let x := fun u => (F.rel s (Z s) i j u).1
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  obtain ⟨hr,hu,v,hv,hv'⟩ := hsplit
  have hr' : 0 < r := he.trans_le hr
  obtain ⟨hh,_,hℓ,_⟩ := pth_regular_flow_scales h.two L hok.level
  have ht' : t-L.I.a ≤ scTau N := by linarith [ht.2,hok.suffix_len]
  obtain ⟨e,he',g,hg,hd⟩ := pth_direct_projection F s (Z s) P Bs T pad Cf cf h i j hs hw
  have hi : Icc L.I.a t ⊆ Icc F.α F.θ := Icc_subset_Icc hok.start (ht.2.trans hok.stop)
  have hstep : Icc L.I.a L.I.b ⊆ Icc F.α F.θ := Icc_subset_Icc hok.start (hok.suffix.trans hok.stop)
  have htau : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have htime := pth_direct_window hok.len hv ht.1 ht' hw' hr'.le x e he' g
    (fun u h => (hd u (hi h)).1) (fun u h => (hd u (hi h)).2) hv' htv
  have hcont := pth_physical_force_cont F.E Z hZ h.env.cut he i j hij
  have hmain := pth_direct_integral hok.order ht.1 htime hr' hw' (fun u => inner ℝ e (x u)) g
    (fun u => ‖F.E.K N ((Z u i).1 - (Z u j).1)‖)
    (fun u h => (hd u (hstep h)).1) (hg.mono hstep) (fun u h => (hd u (hstep h)).2)
    hcont.norm.continuousOn
    (fun u hm => pth_direct_kernel h.env.cut he _ _ e he' hr' (hu u hm) (hrel u hm))
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine (mul_le_mul_of_nonneg_left hmain hq).trans ?_
  change charge N * (64/r^2 * min (L.I.b-L.I.a) (r/w) * (9*(L.I.h + min (scTau N) (r/w)))) ≤
    576 * (charge N / r^2 * min L.I.h (r/w) * (L.I.h + min (scTau N) (r/w)))
  calc
    _ ≤ charge N * (64/r^2 * min L.I.h (r/w) * (9*(L.I.h + min (scTau N) (r/w)))) := by
      gcongr
      exact hok.len
    _ = _ := by ring

end ChaosF.Proofs
