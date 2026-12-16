module
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.CutoffKernel
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
open CoulombCutoff MeasureTheory
#check @tvDist
#check @InformationTheory.klDiv
#check @gradient
#check @LocallyLipschitzOn
#check @inner
example (x y : Pos) : ℝ := inner ℝ x y
