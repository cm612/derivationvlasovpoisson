module

public import ChaosF.Section9.Proofs.LngCPartBase

/-! # Direct counts from the launch catalogue -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (sc Block live)
open S9 Set Classical

variable {N : ℕ} {P : Pm} {D : Block N} {a b M v ρ x : ℝ}

theorem lngC_part_launch (H : lngC_PartBase P D) (Q : Fin N → Prop)
    (g : ℝ) (hc : TubeCounts P D.φ D.t₀ (D.γ 0) D.O Q (sc g N))
    (r w : ℝ) (ha : lngC_part_δ ≤ a) (hr : r ∈ Icc 0 1)
    (hxa : x ≤ a) (hxb : x ≤ b) (hx : x ∈ Icc 0 1) (hw : x+r ≤ w)
    (hwa : w ≤ a+r) (hwb : w ≤ b) (hcore : xb ≤ xT-w)
    (h₁ : r+x+eta ≤ M) (h₂ : 1+3*xT-2*w+g-3*x+eta ≤ M)
    (i : Fin N) : (((lngC_part_set D a b x i).filter Q).card:ℝ) ≤ sc (M-x-500*lngC_part_δ) N := by
  refine lngC_part_count H.n H.eight H.m H.lc H.small H.flow H.range.2 0 le_rfl D.O Q g
    (by simpa only [add_zero] using hc) a b x r 0 w ha hr hxa hxb hx hw hwa
    (by simpa only [add_zero] using hwb) hcore 0 M hr.1 (by simpa only [sub_zero] using h₁)
    (by simpa only [sub_zero] using h₂) 0 le_rfl i _ ?_ ?_
  · intro j hj
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1,hq⟩
  · intro j hj
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.2
    have he := hu.1.2.trans H.range.2
    exact ⟨u,⟨hu.1.1,by simpa using he⟩,by simpa using he,hu⟩

theorem lngC_part_direct (H : lngC_PartBase P D) (hr : lngC_PartRow a b M v ρ)
    (hx : x ∈ Icc 0 v) {r : ℝ} (hd : lngC_PartDirect a b M x r) (i : Fin N) :
    ((lngC_part_set D a b x i).card:ℝ) ≤ sc (M-x-500*lngC_part_δ) N := by
  obtain ⟨ha₀,ha₁,hb₀,hb₁⟩ := hr.range
  obtain ⟨hr₀,hr₁,h₁,h₂⟩ := hd
  have hxv := hx.2.trans hr.speed.2.1
  have hxM := hx.2.trans (show v ≤ M by linarith [hr.speed.2.2, show 0<eta by norm_num [eta]])
  have hxa := hxM.trans hr.power.2
  let w := b-(max (b-a) 0-r)
  have hwa : w ≤ a+r := by unfold w; linarith [le_max_left (b-a) 0]
  have hwb : w ≤ b := by unfold w; linarith
  have hw : x+r ≤ w := by
    unfold w
    rcases max_cases (b-a) 0 with ⟨he,_⟩|⟨he,_⟩
    · rw [he]; linarith
    · rw [he]
      norm_num [xD,xr,eta] at hb₀ hxv
      linarith
  have h₃ : 1+3*xT-2*w+0-3*x+eta ≤ M := by unfold w; linarith
  have hc : TubeCounts P D.φ D.t₀ (D.γ 0) D.O (fun _=>True) (sc 0 N) :=
    by simpa [sc] using H.launch.tubes
  norm_num [xf,xD,xr,xDd,eta] at ha₀ hb₀ hb₁ hxv
  have hbound := lngC_part_launch H _ 0 hc r w (a:=a) (b:=b) (x:=x)
    (by norm_num [lngC_part_δ,eta]; linarith) ⟨hr₀,hr₁.trans (max_le (by linarith) (by norm_num))⟩ hxa
    (by linarith) ⟨hx.1,by linarith⟩ hw hwa hwb (by norm_num [xb,xT,eta]; linarith)
    h₁ h₃ i
  simpa using hbound

theorem lngC_part_secondary (H : lngC_PartBase P D) (hr : lngC_PartRow a b M v ρ)
    (hx : x ∈ Icc 0 v) (i : Fin N) :
    (((lngC_part_set D a (-xDm) x i).filter (Sec D)).card:ℝ) ≤ sc (M-x-500*lngC_part_δ) N ∧
    (((lngC_part_set D a (-xf) x i).filter (Strong D)).card:ℝ) ≤ sc (M-x-500*lngC_part_δ) N := by
  obtain ⟨ha,ha',_⟩ := hr.range
  have hxv := hx.2.trans hr.speed.2.1
  have h₁ : 0+x+eta ≤ M := by linarith [hr.speed.2.2,hx.2,show 0<eta by norm_num [eta]]
  have hm := hr.secondary
  have h₂ : 1+3*xT-2*min a (-xDm)+xrho-3*x+eta ≤ M := by
    linarith [hx.1,show 0<eta by norm_num [eta]]
  have h₃ : 1+3*xT-2*(-xf)+(xrho+(xD-xf))-3*x+eta ≤ M := by
    have hh := min_le_right a (-xDm)
    unfold xDm at hh h₂
    linarith
  norm_num [xf,xr,eta] at ha hxv
  have ha₀ : lngC_part_δ ≤ a := by norm_num [lngC_part_δ,eta]; linarith
  have hx₁ : x ∈ Icc 0 1 := ⟨hx.1,by linarith⟩
  have hxf : x ≤ -xf := by norm_num [xf,eta]; linarith
  have hxDm : x ≤ -xDm := by norm_num [xDm,xf,xD,eta]; linarith
  constructor
  · exact lngC_part_launch H _ _ H.launch.tubes_sec 0 (min a (-xDm)) ha₀ ⟨le_rfl,zero_le_one⟩
      (by linarith) hxDm hx₁ (by rw [add_zero]; exact le_min (by linarith) hxDm)
      (by rw [add_zero]; exact min_le_left _ _) (min_le_right _ _)
      (by have h := min_le_right a (-xDm); norm_num [xb,xT,eta,xDm,xD,xf] at h ⊢)
      h₁ h₂ i
  · exact lngC_part_launch H _ _ H.launch.tubes_strong 0 (-xf) ha₀ ⟨le_rfl,zero_le_one⟩
      (by linarith) hxf hx₁ (by simpa using hxf) (by norm_num [xf,eta]; linarith) le_rfl
      (by norm_num [xb,xT,xf,eta]) h₁ h₃ i

end ChaosF.Proofs
