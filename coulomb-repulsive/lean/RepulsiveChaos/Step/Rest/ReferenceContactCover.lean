module
public import RepulsiveChaos.Step.Rest.PreGeometry
public import RepulsiveChaos.Step.Rest.CubeLength

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Arclength bins cover a curve by radius-d balls, with linear length cost. -/
theorem curve_ball_cover (a b d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L)
    (X : ℝ → Pos) (ell : ℝ → ℝ)
    (hbound : ∀ t ∈ Icc a b,0 ≤ ell t ∧ ell t ≤ L)
    (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, ‖X t-X v‖ ≤ |ell t-ell v|) :
    ∃ centers : Finset Pos, (∀ t∈Icc a b, ∃ x∈centers, ‖X t-x‖<d) ∧
      (centers.card:ℝ)≤1+L/d := by
  let B := Finset.Icc (0:ℤ) ⌊L/d⌋
  let anchor (n : ℤ) : Pos := if h : ∃ t ∈ Icc a b,⌊ell t/d⌋=n then X (Classical.choose h) else 0
  let centers := B.image anchor
  refine ⟨centers,?_,?_⟩
  · intro t ht
    let n := ⌊ell t/d⌋
    have hn : n ∈ B := by
      unfold B
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_nonneg.mpr (div_nonneg (hbound t ht).1 hd.le),
        Int.floor_mono (div_le_div_of_nonneg_right (hbound t ht).2 hd.le)⟩
    have h : ∃ v ∈ Icc a b,⌊ell v/d⌋=n := ⟨t,ht,rfl⟩
    let v := Classical.choose h
    have hv := (Classical.choose_spec h).1
    have hvn := (Classical.choose_spec h).2
    have hdist : |ell t-ell v| < d := by
      have ht₁ := Int.floor_le (ell t/d)
      have ht₂ := Int.lt_floor_add_one (ell t/d)
      have hv₁ := Int.floor_le (ell v/d)
      have hv₂ := Int.lt_floor_add_one (ell v/d)
      rw [hvn] at hv₁ hv₂
      change (n:ℝ) ≤ ell t/d at ht₁
      change ell t/d < (n:ℝ)+1 at ht₂
      have hf1 := (le_div_iff₀ hd).mp ht₁
      have hf2 := (div_lt_iff₀ hd).mp ht₂
      have hg1 := (le_div_iff₀ hd).mp hv₁
      have hg2 := (div_lt_iff₀ hd).mp hv₂
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    refine ⟨anchor n,Finset.mem_image.mpr ⟨n,hn,rfl⟩,?_⟩
    unfold anchor
    rw [dif_pos h]
    exact (hgap t ht v hv).trans_lt hdist
  · have hcard : (centers.card:ℝ)≤B.card := by exact_mod_cast Finset.card_image_le
    have hcount : (B.card:ℝ) ≤ 1+L/d := by
      unfold B
      rw [Int.card_Icc]
      have hfloor : 0 ≤ ⌊L/d⌋ := Int.floor_nonneg.mpr (by positivity)
      have he : 0 ≤ ⌊L/d⌋+1-0 := by omega
      have hcast : (((⌊L/d⌋+1-0).toNat:ℕ):ℝ) = (⌊L/d⌋:ℝ)+1 := by
        have hh := Int.toNat_of_nonneg he
        simp only [sub_zero] at hh ⊢
        exact_mod_cast hh
      rw [hcast]
      linarith [Int.floor_le (L/d)]
    exact hcard.trans hcount

/-- Reference speed changes by at most the field bound times step length. -/
theorem reference_speed_cap {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (back : Bool) (i : Fin N) (t : ℝ) (ht : t∈Icc s.a s.b) :
    ‖(refStep s back t i).2‖≤‖(physical s (stepLaunch s back) i).2‖+Cd*(s.b-s.a) := by
  obtain ⟨hN,hδ,hδ',hσ,hσ',htun,hf,hφ,hZ,ha,hb,hlen⟩ := hs
  let l := stepLaunch s back
  have hl := launch_mem_step T pad Cd cd s ⟨hN,hδ,hδ',hσ,hσ',htun,hf,hφ,hZ,ha,hb,hlen⟩ back
  change l∈Icc s.a s.b at hl
  have hder (r : ℝ) (hr : r∈Icc s.a s.b) :
      HasDerivAt (fun t => (refStep s back t i).2) (E s.f r (refStep s back r i).1) r :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r
      (refStep_deriv T pad Cd cd s ⟨hN,hδ,hδ',hσ,hσ',htun,hf,hφ,hZ,ha,hb,hlen⟩ back r hr i)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun t => (refStep s back t i).2) (C:=Cd)
    (fun r hr => (hder r hr).differentiableAt)
    (fun r hr => by rw [(hder r hr).deriv];exact E_norm_le hf (stop_padded hf ⟨ha.1.trans hr.1,hr.2.trans hb.2⟩) _)
    (convex_Icc s.a s.b) hl ht
  rw [Real.norm_eq_abs] at hmv
  change ‖(refStep s back t i).2-(refStep s back l i).2‖≤Cd*|t-l| at hmv
  have habs : |t-l|≤s.b-s.a := abs_le.mpr ⟨by linarith [hl.2,ht.1],by linarith [hl.1,ht.2]⟩
  have hmv' := hmv.trans (mul_le_mul_of_nonneg_left habs hf.C_pos.le)
  rw [refStep_self T pad Cd cd s ⟨hN,hδ,hδ',hσ,hσ',htun,hf,hφ,hZ,ha,hb,hlen⟩ back i] at hmv'
  have he : (refStep s back t i).2 = (physical s l i).2+((refStep s back t i).2-(physical s l i).2) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right hmv' _)

/-- Radius-d ball cover of one reference curve, paid by launch speed only. -/
theorem reference_path_ball_cover {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (back : Bool) (i : Fin N) (d : ℝ) (hd : 0<d) :
    ∃ centers : Finset Pos, (∀ t∈Icc s.a s.b, ∃ x∈centers, ‖(refStep s back t i).1-x‖<d) ∧
      (centers.card:ℝ)≤1+(s.b-s.a)*(‖(physical s (stepLaunch s back) i).2‖+Cd*(s.b-s.a))/d := by
  let V := ‖(physical s (stepLaunch s back) i).2‖+Cd*(s.b-s.a)
  have hV : 0≤V := by unfold V; exact add_nonneg (norm_nonneg _) (mul_nonneg hs.2.2.2.2.2.2.1.C_pos.le (sub_nonneg.mpr hs.2.2.2.2.2.2.2.2.2.2.1.1))
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  apply curve_ball_cover s.a s.b d ((s.b-s.a)*V) hd (by positivity)
    (fun t => (refStep s back t i).1) (fun t => (t-s.a)*V)
  · intro t ht
    exact ⟨mul_nonneg (sub_nonneg.mpr ht.1) hV,mul_le_mul_of_nonneg_right (by linarith [ht.2]) hV⟩
  · intro t ht v hv
    have hder (r : ℝ) (hr : r∈Icc s.a s.b) :
        HasDerivAt (fun t => (refStep s back t i).1) (refStep s back r i).2 r :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r (refStep_deriv T pad Cd cd s hs back r hr i)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun t => (refStep s back t i).1) (C:=V)
      (fun r hr => (hder r hr).differentiableAt)
      (fun r hr => by rw [(hder r hr).deriv]; exact reference_speed_cap T pad Cd cd s hs back i r hr)
      (convex_Icc s.a s.b) hv ht
    rw [Real.norm_eq_abs] at hmv
    refine hmv.trans_eq ?_
    rw [← sub_mul,abs_mul,abs_of_nonneg hV,show t-s.a-(v-s.a)=t-v by ring,mul_comm]

end RepulsiveChaos.StepRest
