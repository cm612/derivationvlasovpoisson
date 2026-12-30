module

public import RieszChaos.ProofsB.Mid.MidRawCorrection

/-! Joint regularity of the translated three-particle term, for arbitrary smooth
two-point primitives. No estimates on the shift or its source are needed. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem mthree_joint_shift {T : ℝ} {N : ℕ} {p : ℝ → Phase → Phase → ℝ}
    {A : ℝ → Phase → Phase → Pos}
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hA : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => A q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    ContDiffOn ℝ 1 (Function.uncurry (midRawCorrection (N := N) p A))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
  let D := profileTimeInterval T ×ˢ (univ : Set (Config N))
  have hev (i : Fin N) : ContDiffOn ℝ 1 (fun q : ℝ × Config N => q.2 i) D :=
    ((contDiff_apply ℝ (fun _ : Fin N => Phase) i).comp contDiff_snd).contDiffOn
  have he (i j : Fin N) : ContDiffOn ℝ 1
      (fun q : ℝ × Config N => (q.1, q.2 i, q.2 j)) D :=
    contDiffOn_fst.prodMk ((hev i).prodMk (hev j))
  have hterm (i j k : Fin N) : ContDiffOn ℝ 1 (fun q : ℝ × Config N =>
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        p q.1 ((q.2 i).1, (q.2 i).2 + (N : ℝ)⁻¹ • A q.1 (q.2 i) (q.2 k)) (q.2 j) -
          p q.1 (q.2 i) (q.2 j) else 0) D := by
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [ite_eq_left hd]
      have ha : ContDiffOn ℝ 1 (fun q : ℝ × Config N => A q.1 (q.2 i) (q.2 k)) D :=
        hA.comp (he i k) (fun _ hq => ⟨hq.1, mem_univ _⟩)
      have hz : ContDiffOn ℝ 1 (fun q : ℝ × Config N =>
          ((q.2 i).1, (q.2 i).2 + (N : ℝ)⁻¹ • A q.1 (q.2 i) (q.2 k))) D :=
        (hev i).fst.prodMk ((hev i).snd.add ((show ContDiffOn ℝ 1 (fun _ : ℝ × Config N => (N : ℝ)⁻¹) D from contDiffOn_const).smul ha))
      exact (hp.comp (contDiffOn_fst.prodMk (hz.prodMk (hev j)))
        (fun _ hq => ⟨hq.1, mem_univ _⟩)).sub
          (hp.comp (he i j) (fun _ hq => ⟨hq.1, mem_univ _⟩))
    · simp only [ite_eq_right hd]
      exact contDiffOn_const
  exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ContDiffOn.sum fun k _ => hterm i j k)

end RieszChaos.ProofsB
