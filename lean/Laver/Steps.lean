import Laver.Targets
/-! The nine steps together say that the row 11 event forces q(5). -/
namespace Laver
open Targets

theorem row11GivesQ5_of_steps (h1 : Step1_R11C16_R11C32) (h2 : Step2_R11C32_R11C64) (h3 : Step3_R11C64_R10C16)
    (h4 : Step4_R10C16_R10C32) (h5 : Step5_R10C32_R10C64) (h6 : Step6_R10C64_R9C16)
    (h7 : Step7_R9C16_R7C16) (h8 : Step8_R7C16_R5C4) (h9 : Step9_R5C4_R1C16) :
    Row11GivesQ5 :=
  fun h => h9 <| h8 <| h7 <| h6 <| h5 <| h4 <| h3 <| h2 <| h1 <| h

end Laver
