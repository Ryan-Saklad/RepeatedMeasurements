module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedTernary
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedSigns
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedIff

@[expose] public section

/-! # Universal ordered precision criteria with explicit lower laws -/

namespace RepeatedMeasurements.Statistics.Estimation

theorem weightingRepeatsOrderedRealIff : WeightingRepeatsOrderedRealIff :=
  fun R hR hd => weightingRepeatsOrderedIff_of_lower hR hd (weightingRepeatsOrderedRealLower R hR hd)

theorem weightingRepeatsOrderedSignIff : WeightingRepeatsOrderedSignIff :=
  fun R hR hd hp =>
    weightingRepeatsOrderedIff_of_lower hR hd (weightingRepeatsOrderedSignLower R hR hd hp)

end RepeatedMeasurements.Statistics.Estimation
