module

public import RieszChaos.ProofsB.M3.FlowPosition

@[expose] public section

namespace RieszChaos.ProofsB

open Set RepulsiveChaos.ExampleSplit
open scoped ContDiff Nat

/-- Restrict joint continuity on the profile strip to the elapsed-time
interval, with the starting time fixed. -/
theorem mthree_flow_time_slice {E : Type*} [TopologicalSpace E]
    {T s u : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) 1)
    {G : ℝ → ℝ → Phase → E} (x : Pos)
    (hG : Continuous (fun p :
      (profileTimeInterval T ×ˢ profileTimeInterval T : Set (ℝ × ℝ)) × Phase =>
        G p.1.1.1 p.1.1.2 p.2)) :
    Continuous (fun p : Icc (0 : ℝ) u × Pos => G (s+p.1) s (x,p.2)) := by
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  let g : Icc (0 : ℝ) u × Pos → S × Phase :=
    fun p => (⟨(s+p.1,s), ⟨add_nonneg hs.1 p.1.2.1, add_le_add hs.2 (p.1.2.2.trans hu.2)⟩,
      ⟨hs.1, by linarith [hs.2]⟩⟩, (x,p.2))
  have hg : Continuous g := by
    apply Continuous.prodMk
    · exact ((continuous_const.add (continuous_subtypeVal.comp continuous_fst)).prodMk
        continuous_const).subtype_mk _
    · exact continuous_const.prodMk continuous_snd
  exact hG.comp hg

/-- The acceleration along the characteristic has bounded velocity jets
through order three, continuous in elapsed time and velocity. -/
theorem mthree_flow_force_slice
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : Pos,
      let A := fun r w => rieszField α f (s+r) (Φ (s+r) s (x,w)).1
      (∀ r ∈ Icc (0 : ℝ) u, ContDiff ℝ 3 (A r)) ∧
      (∀ j ≤ 3, ContinuousOn (fun p : ℝ × Pos =>
        iteratedFDeriv ℝ j (A p.1) p.2) (Icc 0 u ×ˢ univ)) ∧
      (∀ j ≤ 3, ∀ r ∈ Icc (0 : ℝ) u, ∀ w, ‖iteratedFDeriv ℝ j (A r) w‖ ≤ C) := by
  let G := fun t => rieszField α f (flowClamp T t)
  have hG : JetH unitW 0 3 Pos G := jetH_prG hα hf
  obtain ⟨hGcd, ⟨C₁, hC₁⟩, hGc, -⟩ := jet_to_contDiff 3 hG
  obtain ⟨C₀, hC₀, hC₀bd⟩ := exists_rieszFieldIter_bound hα hf 0
  obtain ⟨hXcd, ⟨B, hB, hXbd⟩, hXc⟩ :=
    mthree_flow_slice hα hf hΦ (m := 3) (by omega) (ContinuousLinearMap.fst ℝ Pos Pos)
  let K := max C₀ C₁
  let D := max B 1
  have hK : 0 ≤ K := hC₀.trans (le_max_left _ _)
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨(6 : ℝ) * K * D^3, by positivity, ?_⟩
  intro s hs u hu x
  dsimp only
  let I := Icc (0 : ℝ) u
  let X : I → Pos → Pos := fun r w => (Φ (s+r) s (x,w)).1
  let F : I → Pos → Pos := fun r => G (s+r)
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
  have ht (r : I) : s+(r : ℝ) ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 r.2.1, add_le_add hs.2 (r.2.2.trans hu.2)⟩
  have hX (r : I) : ContDiff ℝ 3 (X r) := hXcd _ (ht r) s hs' x
  have hFc (j : ℕ) (hj : j ≤ 3) :
      Continuous (fun p : I × Pos => iteratedFDeriv ℝ j (F p.1) p.2) :=
    (hGc j hj).comp (((continuous_const.add (continuous_subtypeVal.comp continuous_fst))).prodMk
      continuous_snd)
  have hXc' (j : ℕ) (hj : j ≤ 3) :
      Continuous (fun p : I × Pos => iteratedFDeriv ℝ j (X p.1) p.2) := by
    exact mthree_flow_time_slice hs hu x (G := fun t a z =>
      iteratedFDeriv ℝ j (fun w => (Φ t a (z.1,w)).1) z.2) (hXc j hj)
  have hcomp := VarSupPicard.timed_comp_jet (I := I) 3 univ univ isOpen_univ
    isOpen_univ X F (fun _ => mapsTo_univ _ _) (fun r => (hX r).contDiffOn)
    (fun r => (hGcd (s+r)).contDiffOn)
    (fun j hj => (hXc' j hj).continuousOn) (fun j hj => (hFc j hj).continuousOn)
  have hEq (r : I) : F r ∘ X r = fun w => rieszField α f (s+r) (Φ (s+r) s (x,w)).1 := by
    funext w
    change rieszField α f (flowClamp T (s+r)) (Φ (s+r) s (x,w)).1 = _
    rw [flowClamp_eq_of_mem (ht r)]
  refine ⟨fun r hr => hEq (⟨r,hr⟩ : I) ▸ contDiffOn_univ.mp (hcomp.1 ⟨r,hr⟩), ?_, ?_⟩
  · intro j hj
    rw [continuousOn_iff_continuous_domRestrict]
    let L : (Icc (0 : ℝ) u ×ˢ (univ : Set Pos) : Set (ℝ × Pos)) → I × Pos :=
      fun p => (⟨p.1.1,p.2.1⟩,p.1.2)
    have hL : Continuous L := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
    have hc := continuousOn_univ.mp (by simpa only [univ_prod_univ] using hcomp.2 j hj)
    exact (hc.comp hL).congr (fun p => by
      change iteratedFDeriv ℝ j (F (L p).1 ∘ X (L p).1) p.1.2 = _
      rw [hEq]; rfl)
  · intro j hj r hr w
    let a : I := ⟨r,hr⟩
    rw [← hEq a]
    have hbound := norm_iteratedFDeriv_comp_le (hGcd (s+a)) (hX a)
      (by exact_mod_cast hj : (j : ℕ∞ω) ≤ (3 : ℕ)) w (C := K) (D := D) ?_ ?_
    · refine hbound.trans (mul_le_mul ?_ (pow_le_pow_right₀ hD hj) (by positivity) (by positivity))
      refine mul_le_mul_of_nonneg_right ?_ hK
      have hfac : j ! ≤ 3 ! := Nat.factorial_le hj
      norm_num at hfac
      exact_mod_cast hfac
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · have hb := hC₀bd (flowClamp T (s+a)) (flowClamp_mem hf.hT _) (X a w)
        exact hb.trans (le_max_left _ _)
      · exact (by simpa [F, unitW] using hC₁ (s+a) (X a w) i hi₀ (hi.trans hj) :
          ‖iteratedFDeriv ℝ i (F a) (X a w)‖ ≤ C₁).trans (le_max_right _ _)
    · intro i hi₀ hi
      exact ((hXbd _ (ht a) s hs' i hi₀ (hi.trans hj) x w).trans (le_max_left _ _)).trans
        (le_self_pow₀ hD (by omega))

end RieszChaos.ProofsB
