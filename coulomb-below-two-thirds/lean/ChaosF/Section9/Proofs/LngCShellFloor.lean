module

public import ChaosF.Section9.Proofs.LngAClosed

/-! Finitely many floor boxes meet the particle histories on a closed time interval. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- The floor box of a particle after transporting its position back by time (s). -/
def lngC_floor (a w s : ℝ) (e : (Fin 3 → ℤ) × (Fin 3 → ℤ)) (x v : Pos) : Prop :=
  ∀ c : Fin 3, ⌊(x c - s * v c) / (a * w)⌋ = e.1 c ∧ ⌊v c / w⌋ = e.2 c

private lemma lngC_floor_meas {I : Set ℝ} (hI : IsClosed I) {q : ℝ → ℝ}
    (hq : ContinuousOn q I) (n : ℤ) :
    MeasurableSet (I ∩ {u | ⌊q u⌋ = n}) := by
  have hlo := (hq.preimage_isClosed_of_isClosed hI (isClosed_Ici (a := (n : ℝ)))).measurableSet
  have hhi := (hq.preimage_isClosed_of_isClosed hI (isClosed_Ici (a := (n : ℝ) + 1))).measurableSet
  refine (hlo.diff hhi).congr ?_
  ext u
  change (u ∈ I ∧ (n : ℝ) ≤ q u) ∧ ¬ (u ∈ I ∧ (n : ℝ) + 1 ≤ q u) ↔
    u ∈ I ∧ ⌊q u⌋ = n
  rw [Int.floor_eq_iff, ← not_le]
  tauto

private lemma lngC_floor_coordinate_finite {ι : Type} [Fintype ι] {r : ℝ}
    (q : ι → ℝ → ℝ) (hq : ∀ i, ContinuousOn (q i) (Icc 0 r)) :
    ∃ S : Finset ℤ, ∀ i u, u ∈ Icc 0 r → ⌊q i u⌋ ∈ S := by
  classical
  have hb (i : ι) : ∃ S : Finset ℤ, ∀ u ∈ Icc 0 r, ⌊q i u⌋ ∈ S := by
    have hc := isCompact_Icc.image_of_continuousOn (hq i)
    obtain ⟨L, hL⟩ := hc.bddBelow
    obtain ⟨U, hU⟩ := hc.bddAbove
    refine ⟨Finset.Icc ⌊L⌋ ⌊U⌋, fun u hu => Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Int.floor_mono (hL ⟨u, hu, rfl⟩)
    · exact Int.floor_mono (hU ⟨u, hu, rfl⟩)
  choose B hB using hb
  refine ⟨Finset.univ.biUnion B, fun i u hu => Finset.mem_biUnion.mpr ?_⟩
  exact ⟨i, Finset.mem_univ _, hB i u hu⟩

theorem lngC_floor_finite {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} {D : S3.Block N}
    (hD : S9.Physical D T pad f) (a w σ : ℝ) :
    ∃ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
      (∀ u ∈ Icc 0 D.tf, ∀ l, ∃ e ∈ S, lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2) ∧
      (∀ e ∈ S, ∃ u ∈ Icc 0 D.tf, ∃ l, lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2) ∧
      (∀ e l, MeasurableSet {u | u ∈ Icc 0 D.tf ∧
        lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2}) := by
  classical
  let X (l : Fin N) (c : Fin 3) (u : ℝ) := ((D.γ u l).1 c - (u - σ) * (D.γ u l).2 c) / (a * w)
  let V (l : Fin N) (c : Fin 3) (u : ℝ) := (D.γ u l).2 c / w
  have hx (l : Fin N) (c : Fin 3) : ContinuousOn (X l c) (Icc 0 D.tf) := by
    have p := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn (lngA_phys_gamma D hD l)
    have v := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn (lngA_phys_vel D hD l)
    exact (p.sub ((continuousOn_id.sub continuousOn_const).mul v)).div_const _
  have hv (l : Fin N) (c : Fin 3) : ContinuousOn (V l c) (Icc 0 D.tf) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) c).comp_continuousOn
      (lngA_phys_vel D hD l)).div_const _
  have hX (c : Fin 3) := lngC_floor_coordinate_finite (fun l => X l c) (fun l => hx l c)
  have hV (c : Fin 3) := lngC_floor_coordinate_finite (fun l => V l c) (fun l => hv l c)
  choose SX hSX using hX
  choose SV hSV using hV
  let B := (Fintype.piFinset SX) ×ˢ (Fintype.piFinset SV)
  refine ⟨B.filter (fun e => ∃ u ∈ Icc 0 D.tf, ∃ l,
    lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2), ?_, ?_, ?_⟩
  · intro u hu l
    let e : (Fin 3 → ℤ) × (Fin 3 → ℤ) := (fun c => ⌊X l c u⌋, fun c => ⌊V l c u⌋)
    have hfloor : lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2 :=
      fun _ => ⟨rfl, rfl⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨?_, u, hu, l, hfloor⟩, hfloor⟩
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun c => hSX c l u hu,
      Fintype.mem_piFinset.mpr fun c => hSV c l u hu⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e l
    have h₁ := MeasurableSet.iInter fun c => lngC_floor_meas isClosed_Icc (hx l c) (e.1 c)
    have h₂ := MeasurableSet.iInter fun c => lngC_floor_meas isClosed_Icc (hv l c) (e.2 c)
    refine ((measurableSet_Icc : MeasurableSet (Icc 0 D.tf)).inter (h₁.inter h₂)).congr ?_
    ext u
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, lngC_floor]
    change (u ∈ Icc 0 D.tf ∧ (∀ c, u ∈ Icc 0 D.tf ∧ ⌊X l c u⌋ = e.1 c) ∧
      (∀ c, u ∈ Icc 0 D.tf ∧ ⌊V l c u⌋ = e.2 c)) ↔
      u ∈ Icc 0 D.tf ∧ ∀ c, ⌊X l c u⌋ = e.1 c ∧ ⌊V l c u⌋ = e.2 c
    exact ⟨fun ⟨hu, hx', hv'⟩ => ⟨hu, fun c => ⟨(hx' c).2, (hv' c).2⟩⟩,
      fun ⟨hu, h⟩ => ⟨hu, fun c => ⟨hu, (h c).1⟩, fun c => ⟨hu, (h c).2⟩⟩⟩

end ChaosF.Proofs
