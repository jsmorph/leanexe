import Demos.LineRating.Theorems
import Demos.LineRating.Examples
import Demos.LineRating.NetworkTheorems
import Demos.LineRating.NetworkExamples
import Demos.LineRating.Module

/-! The axioms of the line rating authorizer's and the network check's theorems and of their
module's theorems, which must be `propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms Demos.LineRating.Spec.leastAttack_le
#print axioms Demos.LineRating.Spec.leastAttack_attained
#print axioms Demos.LineRating.Spec.coolCoeff_mono
#print axioms Demos.LineRating.Spec.coolCoeff_angle_zero
#print axioms Demos.LineRating.Spec.steady_safe
#print axioms Demos.LineRating.Spec.short_safe
#print axioms Demos.LineRating.Spec.admitted_exists
#print axioms Demos.LineRating.Rate.attack_eq
#print axioms Demos.LineRating.Rate.inputValid_admits
#print axioms Demos.LineRating.Rate.rateWith_iff
#print axioms Demos.LineRating.Rate.rateWith_rating
#print axioms Demos.LineRating.Rate.rateWith_sound
#print axioms Demos.LineRating.Rate.shortWith_iff
#print axioms Demos.LineRating.Rate.shortWith_duration
#print axioms Demos.LineRating.Rate.shortWith_sound
#print axioms Demos.LineRating.Theorems.line_valid
#print axioms Demos.LineRating.Theorems.line_low_wind
#print axioms Demos.LineRating.Theorems.rate_sound
#print axioms Demos.LineRating.Theorems.rate_rating
#print axioms Demos.LineRating.Theorems.rate_admits
#print axioms Demos.LineRating.Theorems.short_sound
#print axioms Demos.LineRating.Theorems.short_duration
#print axioms Demos.LineRating.Theorems.short_admits
#print axioms Demos.LineRating.Examples.example_summer
#print axioms Demos.LineRating.Examples.example_cold
#print axioms Demos.LineRating.Examples.example_calm
#print axioms Demos.LineRating.Examples.example_hot
#print axioms Demos.LineRating.Examples.example_ambient
#print axioms Demos.LineRating.Examples.example_length
#print axioms Demos.LineRating.Examples.example_short
#print axioms Demos.LineRating.Examples.example_short_warm
#print axioms Demos.LineRating.Examples.example_short_full
#print axioms Demos.LineRating.Examples.example_short_idle
#print axioms Demos.LineRating.Examples.example_short_range
#print axioms Demos.LineRating.Examples.example_direction_range
#print axioms Demos.LineRating.Examples.example_cross
#print axioms Demos.LineRating.Examples.example_axis
#print axioms Demos.LineRating.Examples.example_attack_zero
#print axioms Demos.LineRating.Examples.example_attack_wrap
#print axioms Demos.LineRating.Examples.example_attack_reverse
#print axioms Demos.LineRating.Examples.example_attack_near
#print axioms Demos.LineRating.Examples.example_width_range
#print axioms Demos.LineRating.Examples.example_low_wind
#print axioms Demos.LineRating.Network.Spec.flow_within
#print axioms Demos.LineRating.Network.Spec.secure_lines_safe
#print axioms Demos.LineRating.Network.Words.checkWith_iff
#print axioms Demos.LineRating.Network.Words.checkWith_overload
#print axioms Demos.LineRating.Network.Words.checkWith_sound
#print axioms Demos.LineRating.Network.Theorems.grid_valid
#print axioms Demos.LineRating.Network.Theorems.check_iff
#print axioms Demos.LineRating.Network.Theorems.check_overload
#print axioms Demos.LineRating.Network.Theorems.check_sound
#print axioms Demos.LineRating.Network.Theorems.network_safe
#print axioms Demos.LineRating.Network.Examples.example_summer
#print axioms Demos.LineRating.Network.Examples.example_cold
#print axioms Demos.LineRating.Network.Examples.example_mixed
#print axioms Demos.LineRating.Network.Examples.example_second
#print axioms Demos.LineRating.Network.Examples.example_order
#print axioms Demos.LineRating.Network.Examples.example_length
#print axioms Demos.LineRating.Module.linerating_exports
#print axioms Demos.LineRating.Module.rate_call
#print axioms Demos.LineRating.Module.short_call
#print axioms Demos.LineRating.Module.check_call
#print axioms Demos.LineRating.Module.linerating_rate
#print axioms Demos.LineRating.Module.linerating_short
#print axioms Demos.LineRating.Module.linerating_check
