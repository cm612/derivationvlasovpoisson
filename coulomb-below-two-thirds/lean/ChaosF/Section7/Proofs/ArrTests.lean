module

public import ChaosF.Section7.Proofs.ArrBundle
public import ChaosF.Section7.Proofs.ArrMonotone
public import ChaosF.Section7.Proofs.ArrCoarse

/-! # Simultaneous tests on a single array -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set

theorem arr_array_tests
    (hv : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => Visits F L back Z (ypos F L back Z) κ Λ₁ S)
    (ht : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => Tubes F L back Z (ypos F L back Z) κ Λ₁ S)
    (hp : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ))
    (hs : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => StrongEdges F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S)
    (hm : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => MarkSums F L back Z (ypos F L back Z) κ Λ₁ S₀ S)
    (hu : ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a),
      OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => MultSums F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => ArrTests F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  have ev : arr_Bundle P Bs T pad Cf cf (fun F L back Z _ Λ₁ _ _ S => Visits F L back Z (ypos F L back Z) κ Λ₁ S) := by
    refine ⟨fun a ha => hv P hP Bs T pad Cf cf κ a hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_visits_mono hh hA h
  have et : arr_Bundle P Bs T pad Cf cf (fun F L back Z _ Λ₁ _ _ S => Tubes F L back Z (ypos F L back Z) κ Λ₁ S) := by
    refine ⟨fun a ha => ht P hP Bs T pad Cf cf κ a hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_tubes_mono hh hA h
  have ep : arr_Bundle P Bs T pad Cf cf (fun F L back Z Λ Λ₁ c S₀ S => PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ)) := by
    refine ⟨fun a ha => hp P hP Bs T pad Cf cf κ a χ hχ hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_prop_mono hn hh hd hA hc h
  have es : arr_Bundle P Bs T pad Cf cf (fun F L back Z Λ Λ₁ c S₀ S => StrongEdges F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S) := by
    refine ⟨fun a ha => hs P hP Bs T pad Cf cf κ a hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_strong_mono hn hh hA hc h
  have em : arr_Bundle P Bs T pad Cf cf (fun F L back Z _ Λ₁ _ S₀ S => MarkSums F L back Z (ypos F L back Z) κ Λ₁ S₀ S) := by
    refine ⟨fun a ha => hm P hP Bs T pad Cf cf κ a hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_mark_mono hh hh' hA h
  have eu : arr_Bundle P Bs T pad Cf cf (fun F L back Z Λ Λ₁ c S₀ S => MultSums F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S) := by
    refine ⟨fun a ha => hu P hP Bs T pad Cf cf κ a hκ ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    exact arr_mult_mono hn hh hl hA hc h
  have eg : arr_Bundle P Bs T pad Cf cf (fun F L back Z _ Λ₁ _ _ S =>
      ∃ S' : Finset (Fin L.nn), S ⊆ S' ∧ F.Coarse (L.I.from' back) Z 20 Λ₁ S') := by
    refine ⟨fun a ha => arr_coarse P hP Bs T pad Cf cf a ha, ?_⟩
    intro N hn F L back Z Λ A B c d S₀ S hh hd hh' hl hA hc h
    obtain ⟨S', hs, hco⟩ := h
    exact ⟨S', hs, arr_coarse_mono hA hco⟩
  refine arr_bundle_map (arr_bundle_join ev (arr_bundle_join et (arr_bundle_join ep
    (arr_bundle_join es (arr_bundle_join em (arr_bundle_join eu eg)))))) ?_ a ha
  rintro N F L b Z Λ A c S₀ S hsub ⟨v,t,p,s,m,u,g⟩
  exact ⟨hsub,v,t,p,s,m,u,g⟩

end ChaosF.Proofs
