module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.Steps
public import RepulsiveChaos.Blocks.Comparison.Arithmetic
public import RepulsiveChaos.Blocks.Comparison.Consumers
public import RepulsiveChaos.Blocks.Comparison.Cross
public import RepulsiveChaos.Blocks.Comparison.Chain
public import RepulsiveChaos.Blocks.Comparison.Decomposition
public import RepulsiveChaos.Blocks.Comparison.Far
public import RepulsiveChaos.Blocks.Comparison.MixedSum
public import RepulsiveChaos.Blocks.Comparison.SmallComponents
public import RepulsiveChaos.Blocks.Comparison.GroupBound
public import RepulsiveChaos.Blocks.Comparison.Integrable

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Filter Classical
open scoped ENNReal
variable {N : ℕ}

/-- List triangle inequality, with uniform scalar multiplication of the mixed term. -/
theorem lw_list_discrepancy {α : Type*} (β : List α) (F G A Y : α → ℝ) (M : ℝ)
    (h : ∀ ab ∈ β, |F ab-G ab| ≤ A ab+M*Y ab) :
    |(β.map F).sum-(β.map G).sum| ≤ (β.map A).sum+M*(β.map Y).sum := by
  induction β with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    rw [show F x+(xs.map F).sum-(G x+(xs.map G).sum) =
      (F x-G x)+((xs.map F).sum-(xs.map G).sum) by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- Integrated form of the slice decomposition on one step. -/
theorem lw_step_integral (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (ab : ℝ × ℝ) (Cs : ℝ)
    (h : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀),
      |largeSlice χ b ab (b.t₀+u)-signedSlice b es u| ≤
        2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+crossSlice b es ab u+groupSlice b es ab u)
    (h1 : IntegrableOn (fun u => largeSlice χ b ab (b.t₀+u)) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h2 : IntegrableOn (signedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h3 : IntegrableOn (farSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h4 : IntegrableOn (mixedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h5 : IntegrableOn (smallSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h6 : IntegrableOn (crossSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)))
    (h7 : IntegrableOn (groupSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀))) :
    |(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),largeSlice χ b ab (b.t₀+u)) -
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),signedSlice b es u)| ≤
      2*(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),farSlice b es ab u) +
      Cs*(∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),mixedSlice b es u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),smallSlice b es ab u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),crossSlice b es ab u) +
      (∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),groupSlice b es ab u) := by
  let I := Icc (ab.1-b.t₀) (ab.2-b.t₀)
  have i1 : IntegrableOn (fun u => 2*farSlice b es ab u) I := h3.const_mul 2
  have i2 : IntegrableOn (fun u => Cs*mixedSlice b es u) I := h4.const_mul Cs
  have i3 : IntegrableOn (fun u => smallSlice b es ab u) I := h5
  have i4 : IntegrableOn (fun u => crossSlice b es ab u) I := h6
  have i5 : IntegrableOn (fun u => groupSlice b es ab u) I := h7
  have j12 : IntegrableOn (fun u => 2*farSlice b es ab u+Cs*mixedSlice b es u) I := i1.add i2
  have j123 : IntegrableOn (fun u => 2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u) I := j12.add i3
  have j1234 : IntegrableOn (fun u => 2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+
      crossSlice b es ab u) I := j123.add i4
  have hg : IntegrableOn (fun u => 2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+
      crossSlice b es ab u+groupSlice b es ab u) I := j1234.add i5
  have hA : IntegrableOn (fun u => |largeSlice χ b ab (b.t₀+u)-signedSlice b es u|) I := (h1.sub h2).abs
  have hsplit : ∫ u in I, (2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+
      crossSlice b es ab u+groupSlice b es ab u) =
      2*(∫ u in I,farSlice b es ab u)+Cs*(∫ u in I,mixedSlice b es u)+(∫ u in I,smallSlice b es ab u)+
        (∫ u in I,crossSlice b es ab u)+(∫ u in I,groupSlice b es ab u) := by
    rw [integral_add j1234 i5, integral_add j123 i4, integral_add j12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul]
  calc
    _ = |∫ u in I, (largeSlice χ b ab (b.t₀+u)-signedSlice b es u)| := by rw [integral_sub h1 h2]
    _ ≤ ∫ u in I, |largeSlice χ b ab (b.t₀+u)-signedSlice b es u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in I, (2*farSlice b es ab u+Cs*mixedSlice b es u+smallSlice b es ab u+
        crossSlice b es ab u+groupSlice b es ab u) :=
      setIntegral_mono_on hA hg measurableSet_Icc h
    _ = _ := hsplit

/-- (LW2) `block_work_comparison`: assembly of the comparison from the proved inputs. -/
theorem block_work_comparison (δ σ T pad Cdata cdata B Csize : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (hsize : 0 < Csize)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (C₀ Cstar : ℝ) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ →
      ∀ (β : List (ℝ × ℝ)) (t₀ len : ℝ), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
      (β.head?.getD (0,0)).1 = t₀ → (β.getLast?.getD (0,0)).2 = t₀+len →
      t₀ ∈ Icc 0 T → t₀+len ≤ T → 0 ≤ len → len ≤ blockH N → (∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)) →
      ∀ omitted : Finset (Fin N), ∀ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
        (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        EntryTraceValid b es → (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
        (∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N) →
        |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
            blockSigned b es len (fun u => score f (t₀+u))| ≤
          C*(logScale N)^K*(mixedImpulse b es len+(blockBudget b:ℝ)^2*spacingD N*blockH N+
            (blockH N/spacingD N)*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨Cfr,Ccr,Cimp,K,Ngeo,hCfr,hCcr,hCimp,hgeo⟩ :=
    lw_consumers δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning ht hδ hδ' hσ hσ' hCfar hC₀ hCs
  obtain ⟨Csl,hCsl,Nsl,hsl⟩ := slice_decomposition χ hχ T pad Cdata cdata tuning ht
  obtain ⟨Cf,hCf,Nf,hf⟩ := far_bound δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning ht hδ hδ' hσ hσ' hsize hCs
  obtain ⟨Csm,hCsm,Nsm,hsm⟩ := small_bound δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfr m₀ tuning ht hδ hδ' hσ hσ'
  obtain ⟨Cg,hCg,Ng,hg⟩ := group_bound δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Cfr Cimp K m₀ tuning ht hδ hδ' hσ hσ'
  obtain ⟨C,hC,harith⟩ := lw_assembly δ hδ hδ' Csl Cf Csm Ccr Cg Csize Cstar tuning.c₀ tuning.c₁ K
    ⟨hCsl,hCf,hCsm,hCcr,hCg,hsize,hCs,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
  refine ⟨C,hC,K+3,max Ngeo (max Nsl (max Nf (max Nsm Ng))),?_⟩
  intro f hdata φ hφ N hN hN2 Z hgood β t₀ len hne hch hhead hlast ht0 ht1 hl0 hlH hmem omitted es
  dsimp only
  intro hgroups hballs htrace hcap hsize'
  let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
  have hctx : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es :=
    ⟨hN2,hdata,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hgood,⟨ht0,ht1,hl0,hlH⟩,
      ⟨hne,hch,hhead,hlast,hmem⟩,htrace,hcap,hsize',hgroups,hballs⟩
  have hg0 : Ngeo ≤ N := by omega
  have hs0 : Nsl ≤ N := by omega
  have hf0 : Nf ≤ N := by omega
  have hsm0 : Nsm ≤ N := by omega
  have hgg0 : Ng ≤ N := by omega
  obtain ⟨hfarrow,hcross⟩ := hgeo N hg0 hN2 f β b es hctx
  obtain ⟨hhstep,hlenEq,hcount⟩ := steps_facts δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es hctx
  obtain ⟨hform1,hform2⟩ := work_block_form χ δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f φ β b es hctx hσ hσ1
  have hdR : stepSide b.tuning N ≤ radiusR b.δ N := by
    change tuning.c₀*spacingD N ≤ radiusR δ N
    have hnR : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
    calc
      _ ≤ spacingD N := mul_le_of_le_one_left (by unfold spacingD; positivity) ht.2.1
      _ ≤ _ := by
        unfold spacingD radiusR
        exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hwindow (u : ℝ) (hu : u ∈ Icc 0 b.len) : b.t₀+u ∈ paddedWindow T pad := by
    change t₀+u ∈ Ioo (-pad) (T+pad)
    exact ⟨by linarith [ht0.1,hu.1,hdata.pad_pos],by linarith [ht1,hu.2,hdata.pad_pos]⟩
  let k : ℝ := blockBudget b
  let Y := mixedImpulse b es b.len
  let Ystep (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),mixedSlice b es u
  let YA := (β.map Ystep).sum
  let F (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),largeSlice χ b ab (b.t₀+u)
  let G (ab : ℝ × ℝ) := ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀),signedSlice b es u
  let A (l : ℝ) := 2*(Cf*k^2*spacingD N*l) +
    Csm*(logScale N)^3*k*((scatterS δ N)^2+scatterS δ N*spacingD N) +
    Csize*likelihoodScale δ N*(Ccr*logScale N^K*(scatterS δ N)^2*(1+l/groupRadius N)) +
    Cg*logScale N^(K+3)*(Csize*likelihoodScale δ N)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)
  have hY0 : ∀ ab, 0 ≤ Ystep ab := fun ab => integral_nonneg (fun u => (mixedSlice_measurable_bdd b es (by omega) hσ hσ1).2.1 u)
  have hYA : 0 ≤ YA := by
    unfold YA
    apply List.sum_nonneg
    intro x hx
    obtain ⟨ab,_,rfl⟩ := List.mem_map.mp hx
    exact hY0 ab
  have hYm : YA ≤ Y := mixed_sum δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es hctx hσ hσ1
  have hk : Cstar*likelihoodScale δ N ≤ k := Nat.le_ceil _
  have hpoint (ab : ℝ × ℝ) (hab : ab ∈ β) : |F ab-G ab| ≤ A (ab.2-ab.1)+(Csl+Cg)*Ystep ab := by
    obtain ⟨ho,hd,hl,hr⟩ := hhstep ab hab
    have hsub : Icc (ab.1-b.t₀) (ab.2-b.t₀) ⊆ Icc 0 b.len := Icc_subset_Icc hl hr
    obtain ⟨I1,I2,I3,I4,I5,I6,I7⟩ := lw_integrable χ hχ T pad Cdata cdata b es ab (by omega) hdata hσ hσ1 hgood ht0 ht1 hsub
    have hpt := lw_step_integral χ b es ab Csl (fun u hu => hsl N hs0 b es rfl hdata hdR hσ hσ1 hgood ab u hu (hwindow u (hsub hu)) ho) I1 I2 I3 I4 I5 I6 I7
    have hF := hf N hf0 f β b es hctx ab hab
    have hS := hsm N hsm0 f β b es hctx hfarrow ab hab
    have hG := hg N hgg0 f β b es hctx hfarrow (fun a v ha hv i => (hcross a v ha hv i).1) ab hab
    have hC := cross_bound δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Ccr K m₀ tuning f β b es hctx hσ hσ1
      (fun a v ha hv i => (hcross a v ha hv i).2) ab hab
    change |F ab-G ab| ≤ _
    refine hpt.trans ?_
    dsimp [A,Ystep,k]
    have hF' := mul_le_mul_of_nonneg_left hF (by norm_num : 0 ≤ (2:ℝ))
    linarith
  have hsum := lw_list_discrepancy β F G (fun ab => A (ab.2-ab.1)) Ystep (Csl+Cg) hpoint
  let ls := β.map (fun ab => ab.2-ab.1)
  have hls (x : ℝ) (hx : x ∈ ls) : 0 ≤ x ∧ x ≤ tuning.c₁*tuning.c₀*spacingD N := by
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hx
    have hh := hhstep ab hab
    refine ⟨by linarith [hh.1],?_⟩
    simpa [stepLength,stepSide,mul_assoc] using hh.2.1
  have hlsSum : ls.sum ≤ blockH N := hlenEq.le.trans hlH
  have hlsCount : (ls.length:ℝ) ≤ ls.sum/(tuning.c₁*tuning.c₀*spacingD N)+1 := by
    dsimp [ls]
    rw [List.length_map,hlenEq]
    simpa [stepLength,stepSide,mul_assoc] using hcount
  have harr := harith N hN2 k Y YA ls hk hYA hYm hls hlsSum hlsCount
  have e1 : (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum = (β.map F).sum := hform1
  have e2 : blockSigned b es len (fun u => score f (t₀+u)) = (β.map G).sum := hform2
  rw [e1, e2]
  refine hsum.trans ?_
  simpa only [ls,List.map_map,Function.comp_def,A,YA,Y,k] using harr

end RepulsiveChaos.BlockTestSplit
