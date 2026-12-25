module

public import ChaosF.Section7.Proofs.StgBdyF

/-! # A two-mark event for direct pairs below the fine radius -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

theorem arr_direct_close (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ y u z : ℝ, scRdir N ≤ y → scBf N/4 ≤ u → z ∈ Icc (F.E.ε N) (scRho N) → y < z →
      ∃ V : Set (Fin 2 → Phase), MeasurableSet V ∧
        (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) V ≤
          ENNReal.ofReal (C*(N:ℝ)^2*y*z^2*u^3) ∧
        ∀ (Z : Config N) (i j : Fin N), spd F L b Z i j ∈ Icc u (2*u) →
          L.I.pr F.E b (Z i) (Z j) ≤ y →
          Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j → ![Z i,Z j] ∈ V := by
  obtain ⟨B,hB,N₁,hfibre⟩ := stg_bdy_mass_fibre P hP Bs T pad Cf cf
  obtain ⟨N₂,hscales⟩ := stg_scale_facts Cf
  obtain ⟨N₃,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄,hlen⟩ := stg_len_le_tau κ hκ
  let C := B*(22+6*κ)
  refine ⟨C,by dsimp [C]; positivity,N₁+N₂+N₃+N₄,?_⟩
  intro F N L b hN h hL y u z hy hu hz hyz
  obtain ⟨A,hL⟩ := hL
  have hn : 1 ≤ N := by have := h.two; omega
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy₀ : 0 < y := (mul_pos (Real.rpow_pos_of_pos hNr _) (Real.rpow_pos_of_pos hNr _)).trans_le hy
  have hu₀ : 0 < u := (div_pos (Real.rpow_pos_of_pos hNr _) (by norm_num)).trans_le hu
  have hz₀ : 0 < z := hy₀.trans hyz
  have ha : L.I.a ∈ Icc F.α F.θ := ⟨hL.start,hL.order.trans (hL.suffix.trans hL.stop)⟩
  have hfrom := stg_from_mem L b hL.order
  have hαb := hL.start.trans hL.order
  have hbθ := hL.suffix.trans hL.stop
  obtain ⟨hcap,hRτ,hRh⟩ := hscales N L.I.h (by omega) (stg_h_le L A hL hn)
  have hτpad := (hpad F N (L.I.from' b) (by omega) h).1
  have hlen' := hlen N (by omega) z u hz₀ hz.2 hu hu₀
  have hCm (t₁ t₂ r v : ℝ) (w₀ : Phase) (h₁ : F.α ≤ t₁) (h₂ : t₁ ≤ t₂)
      (h₃ : t₂ ≤ F.α+scTau N) (hr : 0 < r) (hv : 0 < v) (hgap : 2*r ≤ (t₂-t₁)*(4*v)) :=
    hfibre F N (L.I.from' b) t₁ t₂ r v w₀ (by omega) h h₁ h₂ h₃ hr hv hgap
  obtain ⟨hV,hVm⟩ := stg_k2_class_fix P Bs T pad Cf cf κ hκ L b B hB.le h hn hτpad hαb hbθ
    y u z hy₀ hu₀ hz₀ (by linarith) hlen' hCm
  refine ⟨_,hV,hVm.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hyz.le (mul_nonneg hy₀.le hz₀.le)
    calc
      _ = (C*(N:ℝ)^2*u^3)*(y*z*y) := by dsimp [C]; ring
      _ ≤ (C*(N:ℝ)^2*u^3)*(z*(y*z)) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hmul]) (by positivity)
      _ = _ := by ring
  · intro Z i j hspd hpr hfine
    obtain ⟨_,_,t₂,ht₂,hx₂⟩ := hfine
    obtain ⟨t₁,ht₁,ht₁₂,hr⟩ := stg_bdy_time2 L b Z P Bs T pad Cf cf κ y z u h hκ.le hz₀.le hy₀ hy
      ha hL.order hfrom.1 hfrom.2 hL.suffix hL.stop hL.len hcap hRτ hRh hu i j hspd.1 hspd.2 hpr t₂ ht₂ hx₂
    have ht : t₁ ∈ Icc F.α F.θ := ⟨hL.start.trans ht₁.1,ht₁.2.trans hbθ⟩
    let s := L.I.from' b
    have hv := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t₁ ht
    have htri := norm_add_le ((F.rel s Z i j t₁).2-(F.rel s Z i j F.α).2) ((F.rel s Z i j F.α).2)
    rw [sub_add_cancel] at htri
    have hs₂ : ‖(F.rel s Z i j F.α).2‖ ≤ 2*u := hspd.2
    have hvel : ‖(F.rel s Z i j t₁).2‖ ≤ 4*u := by linarith only [htri,hv,hcap,hu,hs₂,hu₀]
    let l := (22+6*κ)*z/u
    have hl : (11*y+3*κ*z)/u ≤ l :=
      stg_k2_arith κ y z z u u hκ hy₀ hyz le_rfl hu₀ le_rfl (by linarith) hu₀
    have hlo : max F.α (L.I.b-l) ≤ t₁ := max_le ht.1 (by linarith [ht₁₂,hl,ht₂.1])
    have hhi : t₁ ≤ max F.α (L.I.b-l)+l := by linarith [ht₁.2,le_max_right F.α (L.I.b-l)]
    exact ⟨t₁,⟨hlo,hhi⟩,hr,hvel⟩

end ChaosF.Proofs
