module
public import RepulsiveChaos.Blocks.Rescale

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def regularCrossImpulse {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (a t : ℝ) (i : Fin N) : ℝ :=
  ∫ u in Icc a t, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j

noncomputable def regularCrossWork {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (a t : ℝ) (i : Fin N) : ℝ :=
  ∫ u in Icc a t, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
      |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
        ((blockPath b u i).1-(blockPath b u j).1))
        (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))|

/-- B5: co-moving regular cross-group impulse/work. B3/B4 produce occupation
and regular velocity guard. The far force bound is used for exterior impulse,
not in the projected pair calculation. -/
theorem regular_crossing (δ σ T pad Cdata cdata Cocc : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      RegularOccupation b es t Cocc → (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
        stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc) →
      (∀ a v, a ∈ Icc 0 t → v ∈ Icc a t → ∀ i,
        regularCrossImpulse b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          ((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          (1+(v-a)/groupRadius N)) ∧
      blockExterior b es t ≤ C*(blockBudget b*blockH N+mixedImpulse b es t) := by
  sorry

/-- B6: continuation of initially regular source after entry; use initial
velocity, match the actual entry position. -/
noncomputable def enterMoment {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (j : Fin N) : ℝ :=
  sInf ({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u})

noncomputable def continuedPosition {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (j : Fin N) : Pos :=
  if u ≤ enterMoment b es j then (blockPath b u j).1
  else (blockPath b (enterMoment b es j) j).1 +
    (u-enterMoment b es j) • (blockInitial b j).2

noncomputable def radialLog (ε : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (Real.log (1+‖x‖/ε)/‖x‖) • x

noncomputable def velocityJ (W : ℝ) (v : Pos) : Pos :=
  (W^2+‖v‖^2)⁻¹ • v

noncomputable def mixedTest {N : ℕ} (χ : ℝ → ℝ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  (scatterS b.δ N)^2 *
    ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
      let x := (blockPath b u i).1-continuedPosition b es u j
      let v := (blockPath b u i).2-(blockInitial b j).2
      χ (‖x‖/groupRadius N)*inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)

/-- B6: radial monotonicity, derivative at zero and exact derivative of J.
These are deterministic calculus lemmas, including x=0. -/
theorem radialLog_facts (ε W : ℝ) (hε : 0 < ε) (hW : 0 < W) :
    ContDiff ℝ 1 (radialLog ε) ∧
    (∀ x y, inner ℝ (x-y) (radialLog ε x-radialLog ε y) ≥ 0) ∧
    (∀ x w, ‖w‖^2/(ε+‖x‖) ≤ inner ℝ w (fderiv ℝ (radialLog ε) x w)) ∧
    (∀ v h, fderiv ℝ (velocityJ W) v h =
      (W^2+‖v‖^2)⁻¹ • h -
        (2*inner ℝ v h/(W^2+‖v‖^2)^2) • v) := by
  sorry

/-- B7 (D32 complete calculation in BLOCKING-D2b): mixed impulse absorption
on capped prefix. Input block exterior and absolute work supplied by B5,D16;
continued source packing follows from B3/B4. The explicit RHS is II:eq:Y. -/
theorem mixed_impulse_bound (δ σ Cstar C₀ Cocc Cext Cwork : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hocc : 0 < Cocc) (hext : 0 < Cext) (hw : 0 < Cwork) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      mixedImpulse b es t ≤ blockBudget b*blockH N →
      RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      blockExterior b es t ≤ Cext*blockBudget b*blockH N →
      blockImpulse b es t ≤ Cwork*(blockBudget b:ℝ)^2*bumpW δ N*scatterS δ N →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      let lam := localLambda δ N
      mixedImpulse b es t ≤ C*logScale N^K*k*blockH N*
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N) := by
  sorry

end RepulsiveChaos
