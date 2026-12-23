# Part D2c — Blocks

All declarations below are OPEN planning statements, not kernel-checked proofs. Reference to F1–F3/P1–P5 and D16 denotes the exact earlier approved statements; no extra hypothesis of T1. Estimates split into lemmas of ≤150 lines. Constants are always chosen in quantifier order, before f,N, initial labels, paths and selections. For product tests nonvacuity is the exact positive smooth datum S4 on a padded short interval (proved separately), independent marks, and sufficiently large N. For conditional geometric/price tests singleton/empty selection of a collision-free set, or separated straight reference paths with no encounters, gives appropriate bounded-data examples; selected actual-path conditions are proved from product laws. No arbitrary finite measure or default integral is used to replace probability.

## entryBump_exists (B8, ~100 proof lines)

Route: Smooth radial scalar plateau 5..10, constant at origin; compose norm only away 0, extend constant inner.

Nonvacuity: fixed smooth plateau from smoothSwitch; ε=W=1 for radialLog. No distributional assumptions.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Endgame.lean):

```lean
theorem entryBump_exists : ∃ ψ : Pos → ℝ, EntryBump ψ
```

## velocity_entry_charge (B5, ~550 proof lines)

Route: For group while regular, ext acceleration absolute sum ≤C m0(H+s²/W+Hs²/b)+Y' by regular_crossing and far row. Projected virial on that fixed group (size≤m0) gives velocity change C'(s+H+Y'), constants independent C0 once N large since guard only used in separation ratios. Choose C0>4C' and N large. Charge Y' on disjoint groups.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Endgame.lean):

```lean
theorem velocity_entry_charge (δ σ T pad Cdata cdata Cstar Cfar : ℝ) (m₀ : ℕ)
    (hm₀ : 1 ≤ m₀) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hfC : 0 < Cfar) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ → b.m₀=m₀ →
        b.tuning=tuning → RepulsiveData T pad Cdata cdata b.f →
        b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
        0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        (∀ u ∈ Icc 0 t, ∀ x : Pos,
          ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
          stepSide tuning N ≤ pairDist (blockPath b u) i j),
           physicalPairForce δ σ (blockPath b u) i j ≤ Cfar) →
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
        ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
          blockH N ≤ C*(∫ u in Icc 0 e.time,
            ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
              l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
              physicalPairForce δ σ (blockPath b u) i l)
```

## block_entry_count (B8, ~400 proof lines)

Route: For encounter additions use launch triggering centre; distinct groups separated by phase scales, plateau via velocity and free-position guards; entering labels miss all remaining supports. In ordered tie sequence remove before add, decrease ≥W². Sum freely transported test on growing list, exterior gradient O(W), signed internal term; initial/end nonnegative, velocity entries charged by B5. Multiply groups by m0. No postulated entry count.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Endgame.lean):

```lean
theorem block_entry_count (δ σ Cstar C₀ Cext : ℝ)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hext : 0 < Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es →
      (initialBlockSet b).card ≤ (1+b.m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
    ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b →
      blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) →
      (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time,
          ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce δ σ (blockPath b u) i l)) →
      ((blockActive b es t).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale δ N +
        C*(b.m₀:ℝ)*(mixedImpulse b es t/blockH N+
          |blockSigned b es t (fun u z => gradient
            (fun v => encounterBump ψ b es u (z.1,v)) z.2)|/(bumpW δ N)^2+
          blockExterior b es t/bumpW δ N)
```

## growing_block_test (B3–B8, ~1050 proof lines)

Route: Launch group test plus F5 transfer at t0, pick C0 from velocity_entry_charge and Cstar>2+m0. On capped prefix geometry/regular_crossing gives occupation/exterior with arbitrary prefix Cext, apply block_absolute_and_score, mixed impulse bound; strict Y<kH. Nominal bump bound via block_rescaling and nominal_removable_bound, attach physical bump centres/time rescaling. Count entries block_entry_count, o(k) over initial roots, next group≤m0. Prefix may cut tie order, Y continuous and bounds before crossing, contradiction. Signed score scales W²/H=N^-δ/50 strict. Thus all prefixes, no circular bootstrap.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Endgame.lean):

```lean
theorem growing_block_test (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)
```

## large_work_test (B9, ~650 proof lines)

Route: Group consecutive deterministic short intervals into nominal blocks length≤H, allow final shorter; transfer growing_block_test at each deterministic block start. Compare physical signed B work vs large component work: distances≥d cost O(p² D), small components meeting B cost p(s²+sD)/D via V1 and C5, mixed ≤Y, regular groups marked by large comps count O(p), other groups work/impulse by B5 and V1 yields p/D(s²+sD+s³/W). Sum blocks Y+score o(pH), strict S3.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Endgame.lean):

```lean
theorem large_work_test (δ σ T pad Cdata cdata B Csize : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (hsize : 0 < Csize) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower → (∀ t ∈ mesh, t ∈ Icc 0 T) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
        (∀ ab ∈ shortIntervals tuning N t,
          ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
            Csize*likelihoodScale δ N) →
        |largeWork χ δ σ t tuning f φ Z| ≤ C*likelihoodScale δ N*(N:ℝ)^(-γ)
```

## regular_crossing (B5, ~550 proof lines)

Route: While regular distinct groups meeting within b have initial speed>W; project along initial direction until first entry. Per-pair impulse Cs²/U, free-flight ball count in mesh b/U gives CL³(1+h'U/b). Score diff≤C min(1,U); sum speed bins. E_B far absolute+Y, fixed U label before entry interacts with complement regular groups, after entry included E_B. Thus E_U+E_B≤CkH+CY.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Impulse.lean):

```lean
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
      blockExterior b es t ≤ C*(blockBudget b*blockH N+mixedImpulse b es t)
```

## radialLog_facts (B6, ~300 proof lines)

Route: See D32 §1 BLOCKING-D2b: at x=0 log(1+r/ε)/r→1/ε, derivative ε^-1 Id continuous. Radial and tangential eigenvalues ≥(ε+r)^-1, monotonic by line integration. Rational J derivative identity by product rule, valid all v,W>0.

Nonvacuity: fixed smooth plateau from smoothSwitch; ε=W=1 for radialLog. No distributional assumptions.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Impulse.lean):

```lean
theorem radialLog_facts (ε W : ℝ) (hε : 0 < ε) (hW : 0 < W) :
    ContDiff ℝ 1 (radialLog ε) ∧
    (∀ x y, inner ℝ (x-y) (radialLog ε x-radialLog ε y) ≥ 0) ∧
    (∀ x w, ‖w‖^2/(ε+‖x‖) ≤ inner ℝ w (fderiv ℝ (radialLog ε) x w)) ∧
    (∀ v h, fderiv ℝ (velocityJ W) v h =
      (W^2+‖v‖^2)⁻¹ • h -
        (2*inner ℝ v h/(W^2+‖v‖^2)^2) • v)
```

## mixed_impulse_bound (B7/D32, ~1000 proof lines)

Route: Use complete D32 §1–4 BLOCKING-D2b. Continued source free after entry, local packing. Differentiate mixedTest, endpoints/jumps s²k/W, positive Q in inner ball dominates Y; before entry |v|≥W−d0. Annulus and exterior errors. Pair DJ identity monotone, cutoff differences r/(bW²) cost k²s⁴H/(bW²), rank-one cost L kλQ absorb, DJ diff s²P_B/W³. Divide kH substitutions. Cwork,Cext arbitrary prefix constants from B1/B5.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Impulse.lean):

```lean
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
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N)
```

## nominal_removable_bound (B1/D15, ~550 proof lines)

Route: Use STRESS.md D15 unchanged algebra except Tnom replaces p.T in free coordinates, support and long-pair jump split. Since p.T≤Tnom and k≤Tnom, t/Tnom≤1, time/spatial derivative costs 1/Tnom, long jump λk³/Tnom≤λk². Short chord β comparable at endpoints with r≤Tnom, |w|≤11. Majorant removal sum Q+≤C(k+E_B+signed majorant), both signed works bounded by workScale+λk Q+, absorb. No pad actual dynamics or impose actual prefix length≥k.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Rescale.lean):

```lean
theorem nominal_removable_bound (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k:ℝ) ≤ Tnom →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
        |signedGrowingWork p a m (nominalRemovableTest Tnom b)| ≤ C*workScale p delta'
```

## block_rescaling (B1, ~800 proof lines)

Route: Finite enumerate final U with embedding; scale x/ε,v/W,time ε/W. Exterior actual sum from outside fixed U; full path f=0 proves FullStress.Valid and selected StressData. Total ext scaled ≤Cext kH/W, arbitrary Cext fixed; count/poly bounds and λ, T nominal from S3. Occupation complement U via regular occupation. m(t') pullback membership. Score -W^-2 log f on scaled time; extend smoothly in time into pad for global C1 requirements. Differentiating VP twice in velocity gives mixed and free-Hessian derivatives O(ε/W), (1+Tactual) bounded product. Change integration variables yields work factor W².

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Rescale.lean):

```lean
theorem block_rescaling (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ B Cscore : ℝ, 0 < B ∧ 0 < Cscore ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      ∃ p : StressParams, ∃ hN : p.N=N, p.k=blockBudget b ∧
        p.T=t*bumpW δ N/coreRadius δ N ∧ p.lam=localLambda δ N ∧
        fixedStressParams p 5 δ σ B ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) ∧
      ∃ n : ℕ, ∃ a : StressPaths n, StressData p a ∧
      ∃ full : FullStress p a, full.Valid p a ∧ ExteriorOccupation p a full Cocc ∧
        (∀ u ∈ Icc 0 p.T, ∀ i : Fin p.N,
          full.paths.x u i = (coreRadius δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).1 ∧
          full.paths.v u i = (bumpW δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).2) ∧
        (∀ i : Fin p.N, i ∈ Set.range full.embed ↔
          (Fin.cast hN i) ∈ finalBlockSet b es t) ∧
      ∃ m : ℝ → Finset (Fin n), GrowingList p m ∧
        (∀ u ∈ Icc 0 p.T, ∀ i, i ∈ m u ↔ Fin.cast hN (full.embed i) ∈ blockActive b es (coreRadius δ N*u/bumpW δ N)) ∧
        growingExterior p a m ≤ Cext*(p.k:ℝ)*(blockH N)/(bumpW δ N) ∧
        (bumpW δ N)^2*growingImpulse p a m=blockImpulse b es t ∧
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧
        (∀ u ∈ Icc 0 p.T, ∀ z,
          g (u,z) = -((bumpW δ N)^2)⁻¹*
            Real.log (b.f (b.t₀+coreRadius δ N*u/bumpW δ N)
              (coreRadius δ N • z.1,bumpW δ N • z.2))) ∧
        (bumpW δ N)^2*signedGrowingWork p a m g=blockSigned b es t (fun u => score b.f (b.t₀+u))
```

## block_absolute_and_score (B1, ~200 proof lines)

Route: Apply block_rescaling and block_work_rescaled D16 with arbitrary fixed Cext,Cocc before C. Physical impulse and signed equality. No restriction that exterior constant is final one.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Rescale.lean):

```lean
theorem block_absolute_and_score (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      blockImpulse b es t ≤ C*k^2*W*s ∧
      |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*(N:ℝ)^(δ/4)*(k^(3/2:ℝ)*W*s+k^2*s^2)
```

## launch_group_test (B3, ~750 proof lines)

Route: Frozen launch product law: phase edge CH³W⁶, forest on n labels with ≤n/m0 roots count choose(N,n)2^n n^(n-r). Choose m0>1+1/(.06δ), tail exp(-ap). Free positions bounded density; polynomial grids, disjoint batches of C_a L³ marks beat N^C per batch; delete ≤p, extend to groups. Launch tails polynomial.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Selection.lean):

```lean
theorem launch_group_test (δ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∃ omitted : Finset (Fin N),
        (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
        ((initialExceptional δ Z m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
        (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) ∧
        ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
          ((Finset.univ.filter (fun i => i ∉ omitted ∧
            ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3
```

## construct_entries (B4, ~650 proof lines)

Route: Fixed group equivalence relation. Recursively first hit of finite closed velocity/encounter constraints; take deterministic lex order ties, process cascade before next positive interval; every group added once ≤N. Prefix may stop at tied event; finite monotone active set measurable. Guard before first hit, equality at entry. Initial set large and omitted groups.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Selection.lean):

```lean
theorem construct_entries {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v)
```

## regular_block_geometry (B4, ~450 proof lines)

Route: Before entry |V-v0|≤C0H; integrate X-free ≤C0 H²<b/10. Free ball 10b count gives physical 2b O(L³), annuli b..1 yield (1+r/ε)^-3 occupancy O(L⁴) and force row O(1); tail Nε³ and Nq. Distance≥d near contribution q/d² times L³+k=o(1) for fixed tuning. Includes arbitrary target.

Nonvacuity: short collision-free prefix with one selected label and remaining labels separated, or no selected labels; nominal block length is positive, actual prefix can be zero; entry trace may be empty. Prefix hypotheses supplied by B3–B5, not assumed in T1.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Selection.lean):

```lean
theorem regular_block_geometry (δ σ Ca : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCa : 0 < Ca) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
    b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos,
      ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Ca*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      RegularOccupation b es t C ∧
      (∀ u ∈ Icc 0 t, ∀ i ∉ blockActive b es u,
        ‖(blockPath b u i).1-freePosition (blockInitial b) u i‖ ≤
          C₀*(blockH N)^2 ∧ C₀*(blockH N)^2 < groupRadius N/10) ∧
      (∀ u ∈ Icc 0 t, ∀ i,
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
          pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ C)
```
