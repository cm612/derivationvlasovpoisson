module

public import RieszChaos.ProofsB.VarSup.PicardSelection
public import RieszChaos.ProofsB.VarSup.PicardPhysicalBounds
public import RieszChaos.ProofsB.VarSup.PicardRapid
public import RieszChaos.ProofsB.VarSup.PicardWideMeas

/-! # Physical data and measurability for the selected solution map -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set


namespace VarSupPicard

abbrev Flow := ∀ N : ℕ, ℝ → Config N → Config N
abbrev Profile := ℝ → Phase → ℝ

/-- The regularity, positivity and dynamics of one uncut profile and its
particle flows. The profile is the same for every particle number. -/
structure Certificate (α κ : ℝ) (f : Profile) (S : Flow) : Prop where
  hT : 0 < κ+1
  positive : ∀ t ∈ Icc 0 (κ+1), ∀ z, 0 < f t z
  classical : IsClassicalVlasovOnInterval α κ f
  mass : ∀ t ∈ Icc 0 (κ+1), (∫ z, f t z) = 1
  field : BoundedLipschitzOn (κ+1) (fun t z => rieszField α f t (position z))
  score : BoundedLipschitzOn (κ+1) (velocityScore f)
  smooth : ∀ t ∈ Icc 0 (κ+1), ContDiff ℝ (⊤ : ℕ∞) (f t)
  rapid : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 (κ+1), ∀ z,
    japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C
  flow : ∀ N : ℕ, 2 ≤ N → IsRieszParticleFlow α (S N)

variable {α D : ℝ}

theorem Selection.meas (s : Selection α D) {t : ℝ} (ht : t ∈ Ioc 0 s.T) :
    Measurable (fun v : VarSupParams × Phase => s.f v.1 t v.2) := by
  refine varSup_wide_meas (D := D) (L := s.d.L) (fun p => s.f p t)
    (fun p hp => (s.est p hp).pos t)
    (fun p hp => ((s.est p hp).smooth t).continuous)
    (fun p hp => s.off p hp t ht.1) ?_
  exact fun p q hp hq P hP hdist =>
    s.compare p hp _ _ _ (s.est q hq) P hP hdist t ⟨ht.1.le,ht.2⟩

theorem Selection.certificate (s : Selection α D)
    {S : Flow} (hS : ∀ N, 2 ≤ N → IsRieszParticleFlow α (S N))
    {T : ℝ} (ht : T ∈ Ioc 0 s.T) {p : VarSupParams} (hp : VarSupBox varSupEll D p) :
    Certificate α (T-1) (s.f p) S := by
  have h := s.est p (varSup_prior_wide hp)
  have ht' : T ∈ Ioc 0 (s.τ/s.d.L) := ⟨ht.1,ht.2.trans s.hT.2⟩
  have hctrl := (h.physical ht' s.hK s.hA s.hW s.small).ctrl
  have hr := h.rapid (varSup_initial_rapid s.d.L D hp)
  have hsub : Icc 0 (T-1+1) ⊆ Icc 0 (s.τ/s.d.L) := by
    rw [sub_add_cancel]
    exact Icc_subset_Icc_right ht'.2
  have hL := zero_lt_one.trans_le s.d.hL
  refine ⟨by linarith [ht.1],fun t _ => h.pos t,h.classical T ht',
    fun t _ => h.mass t,⟨⟨s.R,s.hR,hctrl.field⟩,⟨s.K*s.d.L,mul_nonneg s.hK hL.le,hctrl.lip⟩⟩,
    ?_,fun t _ => hr.1 t,?_,hS⟩
  · obtain ⟨⟨B,hB,hb⟩,⟨L,hL',hl⟩⟩ := h.score
    exact ⟨⟨B,hB,fun t h => hb t (hsub h)⟩,⟨L,hL',fun t h => hl t (hsub h)⟩⟩
  · intro j k
    obtain ⟨A,hA,ha⟩ := hr.2 j k
    exact ⟨A,hA,fun t _ => ha t⟩

end VarSupPicard
end RieszChaos.ProofsB
