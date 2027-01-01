# Run from the repository root, passing the path to the compiled binary.
function(expect code pattern)
    execute_process(COMMAND "${EXE}" ${ARGN}
        RESULT_VARIABLE status OUTPUT_VARIABLE out ERROR_VARIABLE err)
    if(NOT "${status}" STREQUAL "${code}")
        message(FATAL_ERROR "${ARGN} returned ${status}, expected ${code}\n${out}\n${err}")
    endif()
    if(NOT "${out}\n${err}" MATCHES "${pattern}")
        message(FATAL_ERROR "${ARGN} did not match ${pattern}\n${out}\n${err}")
    endif()
endfunction()

set(next "18446744073709551616")
set(far "340282366920938463463374607431768211456")
set(rect "file:examples/rectangle.txt")
expect(0 "population=85070591730234616022640976484473241797 " solve 25x35 ${rect} 64 ${next})
expect(0 "population=28948022309329048855892746252171976966209896285238117949303080165148312207557 "
       solve --size=25x35 ${rect} 64 ${far})
expect(0 "population=85070591730234616022640976484473241811 "
       solve 64 file:examples/overtake.txt 64 ${next})
expect(0 "population=85070591730234616022640976484473241807"
       verify file:examples/pass-by.txt 64 certificates/pass-by.scj ${next})
expect(0 "LIFE64 2 660 85070591730234616022640976484473241797"
       dump pattern:examples/rectangle.txt 64 ${next})
expect(0 "theorem atTarget [^\n]*${far}" lean ${rect} 64 000${far} --size 25x35)
expect(0 "theorem atMax " lean ${rect} 64 --size 25x35)
expect(1 "nonnegative time" lean ${rect} 64 -1 --size 25x35)
expect(0 "^0" at ${rect} 64 ${next} -${far} ${far} --size 25x35)
expect(0 "^[.][.][.]" view ${rect} 64 ${next} ${far} ${far} 3 2 --size 25x35)
expect(3 "UNKNOWN" solve 64 file:examples/overtake-bad.txt 64 ${next})
expect(3 "UNKNOWN" solve 64 file:examples/same-count.txt 64 ${next})
expect(1 "REJECTED" verify file:examples/overtake-bad.txt 64 certificates/rejected/overtake-bad.scj)
expect(1 "REJECTED" verify file:examples/same-count.txt 64 certificates/rejected/same-count.scj)
expect(1 "initial|size|width|height" solve 35x25 ${rect} 64 ${next})
expect(1 "nonnegative time" solve 25x35 ${rect} 64 -1)
expect(1 "nonnegative time" solve 25x35 ${rect} 64 ${next}x)
expect(1 "integer coordinate" at ${rect} 64 ${next} 1x 2 --size 25x35)
expect(1 "invalid uint64" initial ${next} --size 65x1)
expect(1 "population exceeds" cells ${rect} 64 ${far} 5 --size 25x35)
