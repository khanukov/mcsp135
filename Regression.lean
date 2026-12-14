import MCSP.Online
open MCSP
-- NOT input zero. The output wire is 3.
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,false] 0 == some true
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,false] 1 == some false
-- Forward edge, unused operand, nonzero padding, invalid second AND input.
#guard parse 1 1 [false,true,true,true,true,false,true,true,false,false] 1 == none
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,true] 1 == none
#guard parse 1 1 [false,false,false,false,false,false,false,false,false,true] 1 == none
#guard parse 1 1 [false,true,true,true,false,false,false,false,true,true] 1 == none
#guard parse 1 1 [] 0 == none
-- No common rival, but each coordinate has its own rival.
#guard misses [[true,false]]
    ([false,false],[[false,false],[true,false],[false,true]]) == true
#guard rivals [[[true,false]],[[false,true]]] [[false,true],[true,false]]
    [false,false] [[false,false],[true,false],[false,true]] == true
#guard Streaming.finiteTruth 1 1 (.live [(0,false),(0,true)]) == false
#guard Streaming.finiteTruth 1 1 (.live [(0,true),(1,false)]) == true
